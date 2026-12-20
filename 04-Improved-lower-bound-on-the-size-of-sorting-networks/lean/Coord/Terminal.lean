module

public import Coord.Closure

/-! # The terminal price of a sorted boundary -/
@[expose] public section
namespace Coordinated
open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplinePotential Cells

variable {n S : Nat} {net : Net n} {l : List (Live n S)}
variable {c : Scope S} {y : World S → Bits n} {a : Live n S}

def envelope (y : World S → Bits n) (d : Change S) (w : Fin n) :=
  cap (P d.law (fun x => y x w))

theorem envelope_nn (y : World S → Bits n) (d : Change S) (w : Fin n) :
    0 ≤ envelope y d w := by
  have hu := P_unit d.isLaw (fun x => y x w)
  exact cap_nn hu.1 hu.2

/-- Only endpoint wires can carry unresolved promises, pairs or free bits.
Allow a constant there to cover both their prices and any negative reserve. -/
def allowanceEnds (i j w : Fin n) :=
  (if w=i then (1:Rat) else 0)*500000000 + (if w=j then (1:Rat) else 0)*500000000

theorem choose_allowance (hn : 0<n) :
    ∃ f : Fin n → Rat, (∀ i, 0 ≤ f i) ∧
      (∀ i, i.val=0 ∨ i.val+1=n → 500000000 ≤ f i) ∧ sumFinRat f = 1000000000 := by
  let u : Fin n := ⟨0,hn⟩
  let v : Fin n := ⟨n-1,by omega⟩
  refine ⟨allowanceEnds u v,?_,?_,?_⟩
  · intro i; unfold allowanceEnds; split <;> split <;> decide +kernel
  · intro i hi
    have : i=u ∨ i=v := by
      rcases hi with h|h
      · exact .inl (Fin.ext h)
      · apply Or.inr; apply Fin.ext; change i.val=n-1; omega
    unfold allowanceEnds; split <;> split <;> first | decide +kernel | grind
  · unfold allowanceEnds
    rw [sumFinRat_add,sum_indicator u (fun _ => 500000000),sum_indicator v (fun _ => 500000000)]
    decide +kernel

theorem block_limit (hs : Sorts n net)
    (ha : a.t.Safe c) (hr : Routes net a.w a.p a.t.face)
    (hy : ∀ x, a.t.ok x (y x a.w) (y x a.p)) (d : Change S)
    (f : Fin n → Rat) (hn : ∀ i, 0 ≤ f i)
    (hf : ∀ i, i.val=0 ∨ i.val+1=n → 500000000 ≤ f i) :
    a.t.value d.law d.tax ≤ sumListRat (fun i => envelope y d i + f i) (wires a) := by
  obtain ⟨w,p,A⟩ := a
  have h₁ := (A.price_bounds d.isLaw).2
  have h₂ := ha.floor d.tax d.tax_bounds
  have h₃ := envelope_nn y d w
  have h₄ := envelope_nn y d p
  have h₅ := hn w
  have h₆ := hn p
  have hx : ∀ t, A.face.path t → 500000000 ≤ f w := fun t ht =>
    hf w ((hr.main t ht).endpoints hs)
  dsimp only at h₂ hy ⊢
  cases A with
  | null =>
    change (0:Rat)-0 ≤ 0
    decide +kernel
  | done Y =>
    have he : (fun x => y x w) = Y := funext hy
    have hp := P_unit d.isLaw Y
    have hu : SplineCore.h (P d.law Y) ≤ cap (P d.law Y) := SplineCore.h_env hp.1 hp.2
    simp only [Cell.value,Cell.price,Cell.reserve,wires,Cell.face,Face.slots,sumListRat,
      envelope,he]
    grind
  | free =>
    have := hx true trivial
    simp only [Cell.value,wires,Cell.face,Face.slots,sumListRat]; grind
  | pair h =>
    have := hx (!h) rfl
    simp only [Cell.value,wires,Cell.face,Face.slots,sumListRat]; grind
  | due h I =>
    have := hx h rfl
    simp only [Cell.value,wires,Cell.face,Face.slots,sumListRat]; grind

theorem terminal_limit (hn : 0<n) (hs : Sorts n net)
    (hl : (footprint l).Perm (List.finRange n))
    (hr : ∀ a ∈ l, a.t.Safe c ∧ Routes net a.w a.p a.t.face)
    (hy : ∀ x, Legal l x (y x)) (d : Change S) :
    capital l d ≤ sumFinRat (envelope y d) + 1000000000 := by
  obtain ⟨f,h₁,h₂,h₃⟩ := choose_allowance hn
  let F := fun i => envelope y d i + f i
  have he : sumListRat F (footprint l) = sumFinRat (envelope y d) + 1000000000 := by
    rw [rsum_perm F hl]; change sumFinRat _ = _
    unfold F; rw [sumFinRat_add,h₃]
  rw [← he]
  clear hl he
  induction l with
  | nil => exact Rat.le_refl
  | cons a l ih =>
    obtain ⟨⟨ha,ht⟩,hr⟩ := List.forall_mem_cons.mp hr
    have h₀ := block_limit hs ha ht (fun x => hy x a (.head _)) d f h₁ h₂
    have hh := ih hr (fun x b hb => hy x b (.tail _ hb))
    change a.t.value d.law d.tax + capital l d ≤ sumListRat F (wires a ++ footprint l)
    rw [sumListRat_append]
    unfold F at hh ⊢; grind

end Coordinated
