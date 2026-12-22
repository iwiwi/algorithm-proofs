module
public import Planar.Graph

@[expose] public section

/-! An online running maximum, finite epochs, and the first-override formula.
No planarity hypotheses. Infinity is part of the conclusion. -/
namespace Planar
variable {V E : Type} {G : Graph V E}

theorem least_witness (P : Nat → Prop) {c : Nat} (hc : P c) :
    ∃ d, P d ∧ ∀ a, P a → d ≤ a := by
  induction c using Nat.strongRecOn with
  | ind c ih =>
    by_cases k : ∃ a, a < c ∧ P a
    · obtain ⟨a,ha,hp⟩ := k
      exact ih a ha hp
    · refine ⟨c, hc, fun a h => ?_⟩
      exact Nat.le_of_not_gt fun lt => k ⟨a,lt,h⟩

theorem Walk.shorten {w : E → Nat} {s t : V} {c : Nat}
    (p : Walk G w s t c) :
    ∃ d ≤ c, Exact G w s t (some d) := by
  obtain ⟨d,q,h⟩ := least_witness (Walk G w s t) p
  exact ⟨d,h c p,q,h⟩

theorem exact_exists (G : Graph V E) (w : E → Nat) (s t : V) :
    ∃ ans, Exact G w s t ans := by
  by_cases h : ∃ c, Walk G w s t c
  · obtain ⟨c,p⟩ := h
    obtain ⟨d,_,hd⟩ := p.shorten
    exact ⟨some d,hd⟩
  · exact ⟨none, fun c p => h ⟨c,p⟩⟩

structure Buffer (E : Type) where
  base : E → Nat
  now : E → Nat
  log : List E

namespace Buffer

def start (w : E → Nat) : Buffer E := ⟨w,w,[]⟩

def Valid (a : Buffer E) : Prop :=
  ∀ e, a.now e ≤ a.base e ∧ (a.now e < a.base e → e ∈ a.log)

theorem start_valid (w : E → Nat) : (start w).Valid :=
  fun _ => ⟨Nat.le_refl _, fun h => False.elim (Nat.lt_irrefl _ h)⟩

variable [DecidableEq E]

def step (a : Buffer E) (e : E) (v : Nat) : Buffer E :=
  ⟨set a.base e (max (a.base e) v), set a.now e v, e :: a.log⟩

theorem step_mono (a : Buffer E) (e : E) (v : Nat) :
    ∀ f, a.base f ≤ (a.step e v).base f := by
  intro f
  by_cases h : f = e
  · subst f; simp [step, set]; exact Nat.le_max_left _ _
  · simp [step, set, h]

theorem step_valid {a : Buffer E} (h : a.Valid) (e : E) (v : Nat) :
    (a.step e v).Valid := by
  intro f
  by_cases k : f = e
  · subst f; simp [step, set]; exact Nat.le_max_right _ _
  · simpa [step, set, k] using h f

def process (a : Buffer E) : List (E × Nat) → Buffer E
  | [] => a
  | (e,v)::xs => process (step a e v) xs

def write (w : E → Nat) : List (E × Nat) → E → Nat
  | [] => w
  | (e,v)::xs => write (set w e v) xs

theorem process_inv {a : Buffer E} (h : a.Valid) (xs : List (E × Nat)) :
    (a.process xs).Valid ∧
    (a.process xs).now = write a.now xs ∧
    (a.process xs).log.length = a.log.length + xs.length ∧
    ∀ f, a.base f ≤ (a.process xs).base f := by
  induction xs generalizing a with
  | nil => exact ⟨h,rfl,rfl,fun _ => Nat.le_refl _⟩
  | cons e xs ih =>
    rcases e with ⟨e,v⟩
    obtain ⟨hv,hw,hl,hb⟩ := ih (step_valid h e v)
    refine ⟨hv,hw,?_,fun f => Nat.le_trans (step_mono a e v f) (hb f)⟩
    simp only [process, List.length_cons]
    rw [hl]
    simp only [step, List.length_cons]
    omega
end Buffer

/- A certificate consisting either of one base entry, or a base-to-tail
   entry, a currently cheaper edge, and one current-from-head entry. -/
inductive Offer (G : Graph V E) (a : Buffer E) (s t : V) : Nat → Prop
  | base {c} (h : Exact G a.base s t (some c)) : Offer G a s t c
  | arc {p q} (e : E) (logged : e ∈ a.log) (cheaper : a.now e < a.base e)
      (pre : Exact G a.base s (G.tail e) (some p))
      (post : Exact G a.now (G.head e) t (some q)) :
      Offer G a s t (p + (a.now e + q))

variable {a : Buffer E} {s t : V} {c : Nat}

theorem Offer.realize (h : a.Valid) (o : Offer G a s t c) :
    ∃ b ≤ c, Walk G a.now s t b := by
  cases o with
  | base p => exact p.1.mono (fun e => (h e).1)
  | arc e _ _ pre post =>
    obtain ⟨d,le,path⟩ := pre.1.mono (fun f => (h f).1)
    exact ⟨_, Nat.add_le_add_right le _, path.append (.cons e post.1)⟩

theorem Walk.first_override (h : a.Valid) (p : Walk G a.now s t c) :
    ∃ b ≤ c, Offer G a s t b := by
  induction p with
  | nil s =>
    exact ⟨0, Nat.le_refl _, .base ⟨.nil _, fun _ _ => Nat.zero_le _⟩⟩
  | @cons t d e tail ih =>
    by_cases cheap : a.now e < a.base e
    · obtain ⟨b,hb,pb⟩ := tail.shorten
      exact ⟨_, by simpa using Nat.add_le_add_left hb (a.now e),
        .arc e ((h e).2 cheap) cheap (p := 0) ⟨.nil _, fun _ _ => Nat.zero_le _⟩ pb⟩
    · have same := Nat.le_antisymm (h e).1 (Nat.le_of_not_lt cheap)
      obtain ⟨b,le,o⟩ := ih
      cases o with
      | base p =>
        obtain ⟨b',le',p'⟩ := (Walk.cons e p.1).shorten
        exact ⟨b', by omega, .base p'⟩
      | arc f logged less pre post =>
        obtain ⟨b',le',p'⟩ := (Walk.cons e pre.1).shorten
        exact ⟨_, by omega, .arc f logged less p' post⟩

def Best (P : Nat → Prop) : Option Nat → Prop
  | none => ∀ d, ¬ P d
  | some d => P d ∧ ∀ c, P c → d ≤ c

theorem overlay_exact (h : a.Valid) (G : Graph V E) (s t : V) (ans : Option Nat) :
    Best (Offer G a s t) ans ↔ Exact G a.now s t ans := by
  cases ans with
  | none =>
    constructor
    · intro all c p
      obtain ⟨b,_,o⟩ := p.first_override h
      exact all b o
    · intro all c o
      obtain ⟨b,_,p⟩ := o.realize h
      exact all b p
  | some d =>
    constructor
    · intro best
      have lower : ∀ c, Walk G a.now s t c → d ≤ c := by
        intro c p
        obtain ⟨b,le,o⟩ := p.first_override h
        exact Nat.le_trans (best.2 b o) le
      obtain ⟨b,le,p⟩ := best.1.realize h
      exact ⟨Nat.le_antisymm le (lower b p) ▸ p, lower⟩
    · intro best
      have lower : ∀ c, Offer G a s t c → d ≤ c := by
        intro c o
        obtain ⟨b,le,p⟩ := o.realize h
        exact Nat.le_trans (best.2 b p) le
      obtain ⟨b,le,o⟩ := best.1.first_override h
      exact ⟨Nat.le_antisymm le (lower b o) ▸ o, lower⟩

theorem online_epoch_exact [DecidableEq E] (G : Graph V E) (w : E → Nat)
    (xs : List (E × Nat)) (s t : V) (ans : Option Nat) :
    let b := (Buffer.start w).process xs
    b.log.length = xs.length ∧
      (Best (Offer G b s t) ans ↔ Exact G (Buffer.write w xs) s t ans) := by
  obtain ⟨hv,hw,hl,_⟩ := Buffer.process_inv (Buffer.start_valid w) xs
  refine ⟨by simpa [Buffer.start] using hl, ?_⟩
  rw [overlay_exact hv]
  exact congrArg (fun f => Exact G f s t ans) hw |>.to_iff

end Planar
