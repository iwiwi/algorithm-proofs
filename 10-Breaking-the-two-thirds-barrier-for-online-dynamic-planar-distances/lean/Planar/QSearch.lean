module
public import Planar.Overlay
public import Planar.Cuts

@[expose] public section

/-! Executable exact finite search for the repair and DDG kernels.
    This file uses explicit synchronous passes. It makes no fast
    search assumption. A missing label denotes infinity. -/
namespace Planar.QSearch
open Planar.Credit

abbrev Value := Option Nat
abbrev Row (V : Type) := V → Value
abbrev Table (V : Type) := V → Row V

def plus : Value → Nat → Value
  | none, _ => none
  | some d, k => some (d+k)

def better : Value → Value → Value
  | none, x => x
  | x, none => x
  | some a, some b => some (min a b)

def choose (xs : List Value) (first : Value) := xs.foldr better first

theorem origin {xs : List Value} {first : Value} {d : Nat}
    (out : choose xs first = some d) : first = some d ∨ some d ∈ xs := by
  induction xs with
  | nil => exact .inl out
  | cons x xs ih =>
    change better x (choose xs first) = some d at out
    have h : ∀ a b, better a b = a ∨ better a b = b := by
      intro a b
      cases a <;> cases b <;> simp [better] <;> omega
    rcases h x (choose xs first) with a|b
    · exact .inr (List.mem_cons.mpr (.inl (a.symm.trans out).symm))
    · exact (ih (b.symm.trans out)).imp_right (List.mem_cons_of_mem _)

def AtMost (x : Value) (d : Nat) := ∃ a ≤ d, x = some a

theorem choose_le {xs : List Value} {first : Value} {d : Nat}
    (offer : first = some d ∨ some d ∈ xs) : AtMost (choose xs first) d := by
  induction xs with
  | nil =>
    simp at offer
    exact ⟨d,Nat.le_refl _,offer⟩
  | cons x xs ih =>
    change AtMost (better x (choose xs first)) d
    simp only [List.mem_cons] at offer
    by_cases he : some d = x
    · subst x
      cases choose xs first with
      | none => exact ⟨_,Nat.le_refl _,rfl⟩
      | some b => exact ⟨_,Nat.min_le_left _ _,rfl⟩
    · obtain ⟨a,le,eq⟩ := ih (offer.imp_right (fun t => t.resolve_left he))
      rw [eq]
      cases x with
      | none => exact ⟨_,le,rfl⟩
      | some b => exact ⟨_,Nat.le_trans (Nat.min_le_right _ _) le,rfl⟩

structure Link (V : Type) where
  src : V
  dst : V
  cost : Nat
deriving DecidableEq

variable {V E : Type} {G : Graph V E} {w : E → Nat} {s : V}

/-- Lists of edges need only agree as sets. A witness in the dependent
    mathematical edge type is never consulted at runtime. -/
def Presents (G : Graph V E) (w : E → Nat) (es : List (Link V)) :=
  ∀ a, a ∈ es ↔ ∃ e, a = ⟨G.tail e,G.head e,w e⟩

def Sound (G : Graph V E) (w : E → Nat) (s : V) (r : Row V) :=
  ∀ x d, r x = some d → Walk G w s x d

def Correct (G : Graph V E) (w : E → Nat) (T : Table V) :=
  ∀ s v, Exact G w s v (T s v)

def Complete (G : Graph V E) (w : E → Nat) (s : V) (r : Row V) :=
  ∀ v, Exact G w s v (r v)

theorem Complete.sound {r : Row V} (ok : Complete G w s r) : Sound G w s r := by
  intro x d hx
  have := ok x
  rw [hx] at this
  exact this.1

variable [DecidableEq V]

def seed (s : V) : Row V := fun t => if s = t then some 0 else none

def offers (es : List (Link V)) (r : Row V) (v : V) :=
  es.map fun e => if e.dst = v then plus (r e.src) e.cost else none

def step (es : List (Link V)) (active : V → Bool) (r : Row V) : Row V :=
  fun v => if active v then choose (offers es r v) (r v) else r v

def iterate (es : List (Link V)) (active : V → Bool) (r : Row V) : Nat → Row V
  | 0 => r
  | k+1 => step es active (iterate es active r k)

variable {es : List (Link V)} {active : V → Bool} {r : Row V}

structure Ready (G : Graph V E) (w : E → Nat) (s : V) (active : V → Bool)
    (r : Row V) : Prop where
  sound : Sound G w s r
  start : r s = some 0
  known : ∀ x, active x = false → Exact G w s x (r x)

theorem initial (G : Graph V E) (w : E → Nat) (s : V) :
    Ready G w s (fun _ => true) (seed s) := by
  refine ⟨?_,by simp [seed],by simp⟩
  intro x d h
  simp [seed] at h
  obtain ⟨rfl,rfl⟩ := h
  exact .nil _

theorem advance (present : Presents G w es) (sound : Sound G w s r) :
    Sound G w s (step es active r) := by
  intro v d hv
  unfold step at hv
  split at hv
  · rcases origin hv with h | h
    · exact sound v d h
    obtain ⟨a,ha,e⟩ := List.mem_map.mp h
    obtain ⟨f,rfl⟩ := (present a).mp ha
    simp only at e
    split at e
    · rename_i eq
      subst v
      cases k : r (G.tail f) with
      | none => simp [k,plus] at e
      | some z =>
        simp only [k,plus,Option.some.injEq] at e
        subst d
        simpa using (sound _ _ k).append (.cons f (.nil _))
    · contradiction
  · exact sound v d hv

theorem keep {v : V} {d : Nat} (old : r v = some d) :
    AtMost (step es active r v) d := by
  unfold step
  split
  · exact choose_le (.inl old)
  · exact ⟨_,Nat.le_refl _,old⟩

theorem ready_step (present : Presents G w es) (ok : Ready G w s active r) :
    Ready G w s active (step es active r) := by
  refine ⟨advance present ok.sound,?_,?_⟩
  · obtain ⟨a,l,e⟩ := keep (es:=es) (active:=active) ok.start
    exact (show a = 0 by omega) ▸ e
  · intro x hx
    simpa [step,hx] using ok.known x hx

omit [DecidableEq V] in
theorem tight {v : V} {d : Nat} (sound : Sound G w s r)
    (h : Exact G w s v (some d)) (u : AtMost (r v) d) : r v = some d := by
  obtain ⟨a,le,ha⟩ := u
  have lo := h.2 _ (sound _ _ ha)
  exact (Nat.le_antisymm le lo) ▸ ha

theorem persists {v : V} (present : Presents G w es) (ok : Ready G w s active r)
    (best : Exact G w s v (r v)) : Exact G w s v (step es active r v) := by
  have good : Sound G w s (step es active r) := advance present ok.sound
  cases hr : r v with
  | none =>
    rw [hr] at best
    cases h : step es active r v with
    | none => exact best
    | some d => exact False.elim (best _ (good v d h))
  | some d =>
    rw [hr] at best
    rw [tight good best (keep hr)]
    exact best

theorem edge_step (present : Presents G w es) (ok : Ready G w s active r)
    (e : E) {a : Nat} (prev : r (G.tail e) = some a)
    (exact : Exact G w s (G.head e) (some (a+w e))) :
    step es active r (G.head e) = some (a+w e) := by
  apply tight (advance present ok.sound) exact
  unfold step
  split
  · apply choose_le
    right
    apply List.mem_map.mpr
    exact ⟨⟨_,_,_⟩,(present _).mpr ⟨e,rfl⟩,by simp [prev,plus]⟩
  · rename_i h
    exact ⟨_,Nat.le_refl _,
      exact_unique (ok.known _ (by simpa using h)) exact⟩

/-- On an optimal path to a missing exact label, the first missing
    vertex becomes exact in this pass. Zero-cost cycles are allowed. -/
theorem progress_path (present : Presents G w es) (ok : Ready G w s active r)
    {x t : V} {a d : Nat} (p : Walk G w x t d) (hx : r x = some a)
    (best : Exact G w s t (some (a+d))) (missing : ¬Exact G w s t (r t)) :
    ∃ v, ¬Exact G w s v (r v) ∧ Exact G w s v (step es active r v) := by
  induction p generalizing a with
  | nil =>
    rw [hx] at missing
    exact False.elim (missing best)
  | @cons t d e p ih =>
    have first : Exact G w s (G.head e) (some (a+w e)) := by
      refine ⟨?_,?_⟩
      · simpa using (ok.sound _ _ hx).append (.cons e (.nil _))
      · intro c q
        have := best.2 _ (q.append p)
        omega
    have arrived := edge_step present ok e hx first
    by_cases h : Exact G w s (G.head e) (r (G.head e))
    · have he := exact_unique h first
      rw [← Nat.add_assoc] at best
      exact ih he best missing
    · exact ⟨_,h,arrived.symm ▸ first⟩

omit [DecidableEq V] in
theorem strict_total (xs : List V) (f g : V → Nat)
    (le : ∀ x, f x ≤ g x) {v : V} (mem : v ∈ xs) (lt : f v < g v) :
    total f xs < total g xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [total,total]
    rcases List.mem_cons.mp mem with h | h
    · subst x
      exact Nat.add_lt_add_of_lt_of_le lt (total_le _ _ _ (fun i _ => le i))
    · exact Nat.add_lt_add_of_le_of_lt (le _) (ih h)

theorem terminate (vs : List V) (all : ∀ v, v ∈ vs) (present : Presents G w es)
    (ok : Ready G w s active r) : Complete G w s (iterate es active r vs.length) := by
  classical
  let loss := fun (row : Row V) v => if Exact G w s v (row v) then 0 else 1
  have inv : ∀ i, Ready G w s active (iterate es active r i) := by
    intro i
    induction i with
    | zero => exact ok
    | succ i ih => exact ready_step present ih
  have dec : ∀ i, Complete G w s (iterate es active r i) ∨
      total (loss (iterate es active r i)) vs + i ≤ vs.length := by
    intro i
    induction i with
    | zero =>
      right
      have h := total_le vs (loss r) (fun _ => 1) (by intro; unfold loss; split <;> simp)
      simpa [total_const,iterate] using h
    | succ i ih =>
      let z := iterate es active r i
      have good := inv i
      have hold : ∀ v, Exact G w s v (z v) → Exact G w s v (step es active z v) :=
        fun _ => persists present good
      by_cases done : Complete G w s z
      · exact .inl (fun v => hold v (done v))
      obtain ⟨t,missing⟩ := Classical.not_forall.mp done
      obtain ⟨ans,truth⟩ := exact_exists G w s t
      cases ans with
      | none =>
        cases h : z t with
        | none => exact False.elim (missing (h.symm ▸ truth))
        | some d => exact False.elim (truth _ (good.sound t d h))
      | some d =>
        have best : Exact G w s t (some (0+d)) := by simpa using truth
        obtain ⟨v,old,new⟩ := progress_path present good truth.1 good.start best missing
        have le : ∀ x, loss (step es active z) x ≤ loss z x := by
          intro x
          unfold loss
          split <;> split <;> try omega
          rename_i no yes
          exact False.elim (no (hold _ yes))
        have lt := strict_total vs _ _ le (all v)
          (show loss (step es active z) v < loss z v by simp [loss,old,new,z] at *)
        right
        have upper := ih.resolve_left done
        change total (loss (step es active z)) vs + (i+1) ≤ vs.length
        change total (loss z) vs + i ≤ vs.length at upper
        omega
  rcases dec vs.length with final | zero
  · exact final
  · intro v
    by_cases hv : Exact G w s v (iterate es active r vs.length v)
    · exact hv
    · have l := strict_total vs (fun _ => 0) (loss (iterate es active r vs.length))
        (fun _ => Nat.zero_le _) (all v) (by simp [loss,hv])
      omega

def search (vs : List V) (es : List (Link V)) (s : V) :=
  iterate es (fun _ => true) (seed s) vs.length

theorem search_correct (vs : List V) (all : ∀ v, v ∈ vs) (present : Presents G w es) :
    Correct G w (search vs es) :=
  fun s => terminate vs all present (initial G w s)

end Planar.QSearch
