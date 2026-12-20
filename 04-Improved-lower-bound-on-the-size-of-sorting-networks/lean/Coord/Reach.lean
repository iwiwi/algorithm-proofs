module

public import Coord.Wires

/-! # The joint realizability invariant -/
@[expose] public section
namespace Coordinated
open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplinePotential Cells

variable {n S : Nat} {net : Net n} {l l' : List (Live n S)}
variable {w p : Fin n} {A : Cell S} {b : Change S → Rat}
variable {x : World S} {y z : Bits n}

theorem snoc_apply (s : Net n) (c : CE n) (u : Bits n) :
    applyNet (s++[c]) u = c.applyBool (applyNet s u) := by
  induction s generalizing u with
  | nil => rfl
  | cons a s ih => exact ih _

theorem snoc_cost (s : Net n) (c : CE n) (u : Bits n) :
    (collisions (s++[c]) u : Rat) = (collisions s u : Rat) +
      indBool (applyNet s u c.lo != applyNet s u c.hi) := by
  induction s generalizing u with
  | nil =>
    simp only [List.nil_append,collisions,applyNet,Nat.add_zero]
    cases u c.lo <;> cases u c.hi <;> decide +kernel
  | cons a s ih =>
    simp only [List.cons_append,collisions,applyNet,Rat.natCast_add,ih]
    grind

def Legal (l : List (Live n S)) (x : World S) (y : Bits n) :=
  ∀ a ∈ l, a.t.ok x (y a.w) (y a.p)

theorem legal_cons : Legal (⟨w,p,A⟩::l) x y ↔ A.ok x (y w) (y p) ∧ Legal l x y :=
  List.forall_mem_cons

def dues (l : List (Live n S)) (y : Bits n) :=
  sumListRat (fun a => a.t.debt (y a.w) (y a.p)) l

def capital (l : List (Live n S)) (d : Change S) :=
  sumListRat (fun a => a.t.value d.law d.tax) l

theorem dues_cons : dues (⟨w,p,A⟩::l) y = A.debt (y w) (y p) + dues l y := rfl
theorem capital_cons (d : Change S) :
    capital (⟨w,p,A⟩::l) d = A.value d.law d.tax + capital l d := rfl

/-- A single booked amount and a single list of realized signals work
for every law and every legal continuation, with no independence premise. -/
def Reach (net : Net n) (l : List (Live n S)) (budget : Change S → Rat) : Prop :=
  ∃ book : Amount S,
    (∀ x y, Legal l x y → ∃ u, applyNet net u = y ∧
      book x + dues l y ≤ (collisions net u : Rat)) ∧
    ∀ d : Change S, V*n ≤ E d.law book + capital l d + budget d

theorem Reach.perm (h : Reach net l b) (e : l.Perm l') : Reach net l' b := by
  obtain ⟨book,h1,h2⟩ := h
  refine ⟨book,fun x y hy => ?_,fun d => ?_⟩
  · unfold dues; rw [← rsum_perm _ e]
    exact h1 x y (fun a ha => hy a (e.mem_iff.mp ha))
  · unfold capital; rw [← rsum_perm _ e]; exact h2 d

theorem Reach.turn (h : Bool) (hr : Reach net (⟨w,p,.pair h⟩::l) b) :
    Reach net (⟨p,w,.pair (!h)⟩::l) b := by
  obtain ⟨book,h1,h2⟩ := hr
  refine ⟨book,fun x y hy => ?_,fun d => h2 d⟩
  obtain ⟨ha,hb⟩ := legal_cons.mp hy
  have hh : (Cell.pair h).ok x (y w) (y p) ∧
      (Cell.pair (S:=S) (!h)).debt (y p) (y w) = (Cell.pair (S:=S) h).debt (y w) (y p) := by
    revert ha
    cases h <;> cases y w <;> cases y p <;> simp only [Cell.ok,Cell.debt,sign] <;> decide +kernel
  rw [dues_cons,hh.2]
  exact h1 x y (legal_cons.mpr ⟨hh.1,hb⟩)

theorem Cell.congr (a : Live n S) (he : ∀ i ∈ wires a, z i = y i) :
    (a.t.ok x (y a.w) (y a.p) → a.t.ok x (z a.w) (z a.p)) ∧
    a.t.debt (z a.w) (z a.p) = a.t.debt (y a.w) (y a.p) := by
  obtain ⟨w,p,A⟩ := a
  cases A <;> simp only [wires,Cell.face,Face.slots,List.forall_mem_cons] at he
  all_goals simp only [Cell.ok,Cell.debt] <;> grind

theorem Legal.change (h : Legal l x y) (he : ∀ i ∈ footprint l, z i = y i) :
    Legal l x z ∧ dues l z = dues l y := by
  have hc := fun a (ha : a ∈ l) =>
    Cell.congr (x:=x) a (fun i hi => he i (List.mem_flatMap.mpr ⟨a,ha,hi⟩))
  exact ⟨fun a ha => (hc a ha).1 (h a ha),sumListRat_congr _ _ l (fun a ha => (hc a ha).2)⟩

theorem Reach.self {c : CE n} (hr : Reach net l b) (h : c.lo = c.hi) :
    Reach (net++[c]) l b := by
  obtain ⟨book,h1,h2⟩ := hr
  refine ⟨book,fun x y hy => ?_,h2⟩
  obtain ⟨u,he,hv⟩ := h1 x y hy
  refine ⟨u,?_,?_⟩
  · rw [snoc_apply,he]
    funext i
    by_cases hi : i=c.hi <;> simp [CE.applyBool,h,hi]
  · simpa [snoc_cost,h,ib_zero,Rat.add_zero] using hv

end Coordinated
