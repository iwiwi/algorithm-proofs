module

public import Coord.Frame

/-! # Extreme paths and their preservation -/
@[expose] public section
namespace Coordinated
open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplinePotential Cells

variable {n R : Nat} {net : Net n} {w p q : Fin n} {c : CE n} {t o : Bool}

/-- With background t, the unique exception propagates to the
all-maximum output if t is false, and to the all-minimum output if true. -/
def spike (t : Bool) (w : Fin n) : Bits n := fun i => if i=w then !t else t
def Path (net : Net n) (t : Bool) (w : Fin n) := ∃ u, applyNet net u = spike t w

theorem Path.start (t : Bool) (w : Fin n) : Path [] t w := ⟨spike t w,rfl⟩

theorem Path.other (h : Path net t w) (hw : Away c w) :
    Path (net++[c]) t w := by
  obtain ⟨u,hu⟩ := h
  refine ⟨u,?_⟩
  rw [snoc_apply,hu]
  funext i
  have h1 := Ne.symm hw.1
  have h2 := Ne.symm hw.2
  by_cases hi : i=c.lo
  · simp [CE.applyBool,hi,spike,h1,h2]
  by_cases hj : i=c.hi
  · simp [CE.applyBool,hj,spike,h1,h2]
  · simp [CE.applyBool,hi,hj]

theorem Path.into (h : Path net t c.lo ∨ Path net t c.hi) (hd : c.lo ≠ c.hi) :
    Path (net++[c]) t (right c t) := by
  rcases h with ⟨u,hu⟩ | ⟨u,hu⟩
  all_goals
    refine ⟨u,?_⟩
    rw [snoc_apply,hu]
    funext i
    cases t <;> by_cases hi : i=c.lo <;> by_cases hj : i=c.hi <;>
      simp [CE.applyBool,hi,hj,spike,right,orient,hd,Ne.symm hd] <;> grind

theorem Path.endpoints (h : Path net t w) (hs : Sorts n net) :
    w.val = 0 ∨ w.val+1 = n := by
  obtain ⟨u,hu⟩ := h
  have hy := hs u; rw [hu] at hy
  by_cases h₁ : w.val=0
  · exact .inl h₁
  by_cases h₂ : w.val+1=n
  · exact .inr h₂
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨w.val+1,by omega⟩
  have hi : i ≠ w := fun e => h₁ (congrArg Fin.val e.symm)
  have hj : j ≠ w := fun e => Nat.succ_ne_self _ (congrArg Fin.val e)
  cases t
  · have := hy w j (Nat.le_succ _) (by simp [spike])
    simp [spike,hj] at this
  · have := hy i w (Nat.zero_le _) (by simp [spike,hi])
    simp [spike] at this

structure Routes (net : Net n) (w p : Fin n) (a : Face) : Prop where
  main : ∀ t, a.path t → Path net t w
  mate : ∀ h, a = .pair h → Path net h p

def Routed (net : Net n) (l : List (Plan n R)) :=
  ∀ a ∈ l, Routes net a.w a.p a.t.face

theorem routed_cons {a : Code R} {r : List (Plan n R)} :
    Routed net (⟨w,p,a⟩::r) ↔ Routes net w p a.face ∧ Routed net r := List.forall_mem_cons

theorem Routes.null : Routes net w p .null :=
  ⟨fun _ h => False.elim h,fun _ h => by contradiction⟩

theorem Routes.done : Routes net w p .done :=
  ⟨fun _ h => False.elim h,fun _ h => by contradiction⟩

theorem Routes.due (h : Path net t w) : Routes net w p (.due t) :=
  ⟨fun _ h' => by cases (show _ = t from h'); exact h,fun _ h => by contradiction⟩

theorem Routes.pair (h : Path net (!t) w) (h' : Path net t p) : Routes net w p (.pair t) := by
  constructor
  · intro v e; change v = !t at e; subst v; exact h
  · intro v e; cases e; exact h'

theorem Routes.turn (h : Routes net w p (.pair t)) : Routes net p w (.pair (!t)) :=
  .pair (by rw [Bool.not_not]; exact h.mate _ rfl) (h.main _ rfl)

theorem Routes.siblings (h : Routes net c.lo c.hi (.pair t)) (hd : c.lo ≠ c.hi) :
    Routes (net++[c]) c.lo c.hi (.pair false) := by
  have h1 := h.main (!t) rfl
  have h2 := h.mate t rfl
  apply Routes.pair
  · change Path _ true (right c true)
    apply Path.into _ hd
    cases t
    · exact .inl h1
    · exact .inr h2
  · change Path _ false (right c false)
    apply Path.into _ hd
    cases t
    · exact .inr h2
    · exact .inl h1

theorem Routes.other {a : Face} (h : Routes net w p a)
    (hw : ∀ i ∈ a.slots w p, Away c i) : Routes (net++[c]) w p a := by
  refine ⟨fun v hv => (h.main _ hv).other (hw w ?_),fun v hv => (h.mate _ hv).other (hw p ?_)⟩
  · apply Face.starts
    rintro rfl; cases hv
  · rw [hv]; simp [Face.slots]

theorem Routed.other {r : List (Plan n R)} (h : Routed net r)
    (hr : ∀ i ∈ layout r, Away c i) : Routed (net++[c]) r :=
  fun a ha => (h a ha).other (fun i hi => hr i (List.mem_flatMap.mpr ⟨a,ha,hi⟩))

theorem Face.path_flip (a : Face) (t o : Bool) : (a.flip o).path t → a.path (sign o t) := by
  cases a with
  | pair h | due h => cases t <;> cases o <;> cases h <;> simp [Face.flip,Face.path,sign]
  | _ => exact id

theorem Face.unflip {a : Face} (h : a.flip o = .pair t) : a = .pair (sign o t) := by
  cases a <;> simp_all [Face.flip]
  rw [← h,sign_sign]

theorem Routes.side {a d : Face} (h : Routes net w p a)
    (hp : ∀ j, a = .pair j → Away c p) (hs : Face.side (a.flip o) d) :
    Routes (net++[c]) p p (d.flip o) := by
  cases e : a.flip o <;> rw [e] at hs <;> simp only [Face.side] at hs
  case pair j =>
    rcases hs with rfl|rfl
    · exact .done
    · exact .due ((h.mate _ (Face.unflip e)).other (hp _ (Face.unflip e)))
  all_goals subst d; exact .null

theorem Routes.outputs {a b l u : Face}
    (ha : Routes net c.lo p a) (hb : Routes net c.hi q b)
    (hd : c.lo ≠ c.hi) (hm : Face.middle (a.flip o) (b.flip o) l u) :
    Routes (net++[c]) (left c o) (right c o) (l.flip o) ∧
    Routes (net++[c]) (right c o) (left c o) (u.flip o) := by
  have hpath : ∀ t, (a.flip o).path t ∨ (b.flip o).path t →
      Path (net++[c]) (sign o t) (right c (sign o t)) := by
    intro t h
    apply Path.into _ hd
    exact h.imp (fun h => ha.main _ (Face.path_flip _ _ _ h)) (fun h => hb.main _ (Face.path_flip _ _ _ h))
  have e : right c (!o) = left c o := by cases o <;> rfl
  have hl : (a.flip o).path true ∨ (b.flip o).path true → Path (net++[c]) (!o) (left c o) := by
    simpa only [sign_lo,e] using hpath true
  have hu : (a.flip o).path false ∨ (b.flip o).path false → Path (net++[c]) o (right c o) := by
    simpa only [sign_hi] using hpath false
  rcases hm with ⟨rfl,rfl,he,_⟩|⟨h₁,h₂⟩
  · simp only [Face.flip,sign_hi]
    exact ⟨.pair (hl (.inl (by rw [he]; trivial))) (hu (.inl (by rw [he]; trivial))),.null⟩
  constructor
  · rcases h₁ with rfl|⟨rfl,h⟩
    · exact .done
    · simp only [Face.flip,sign_lo]; exact .due (hl h)
  · rcases h₂ with rfl|⟨rfl,h⟩
    · exact .done
    · simp only [Face.flip,sign_hi]; exact .due (hu h)

end Coordinated
