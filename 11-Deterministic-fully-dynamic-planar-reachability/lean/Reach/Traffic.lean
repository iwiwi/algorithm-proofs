module
public import Reach.Charging

@[expose] public section

/-! A full construction counts each table at most twice. Give
whole-root reuse a separate handle count, including its reflection
bit, and charge every other operation in the update. -/
namespace Reach.Tape
open Flux Contours Thirds Cost
variable {E F : Type} [DecidableEq F] {p : Ends Nat E}
    {d : Ends F E} {r : Dart E → Dart E} {L : List E}
    {R : Panel p d r L} {M : E → Rel Nat} {B W : Nat} {bank : Cache}
    {f visits vol n : Nat} {h : Archive M B W R}

theorem Archive.top_volume (t : Archive M B W R) :
    itemCost R t.table ≤ t.payload+1 ∧ 1 ≤ t.nodes := by
  cases t <;> rw [table,nodes,payload] <;> unfold itemCost <;> omega

theorem Repair.full (z : Repair bank h f visits vol) :
    visits+vol+itemCost R h.table ≤ 2*h.payload + 6*h.nodes := by
  induction z with
  | share h =>
    have := h.top_volume; omega
  | leaf t l eq b _ =>
    rw [Archive.table,Archive.payload,Archive.nodes,eq]
    unfold itemCost; omega
  | @bind R C t u child m a b _ _ ih =>
    have := ih false; have := ih true
    rw [Archive.table,Archive.payload,Archive.nodes]
    unfold itemCost at *
    omega

def traffic (f v w : Nat) := if f = 0 then 0 else v+w

theorem Repair.reused (z : Repair bank h 0 visits vol) :
    visits = 1 ∧ vol = 0 ∧ ∃ old b, bank h.layout old ∧ h.records = old.map (reflect b) := by
  cases z with
  | share _ b entries old same => exact ⟨rfl,rfl,_,_,old,same⟩

theorem Repair.account (z : Repair bank h f visits vol) :
    traffic f visits vol ≤ visits+vol ∧ visits+vol ≤ traffic f visits vol+1 := by
  rw [traffic]
  split
  · rename_i eq
    subst f
    have := z.reused
    omega
  omega

theorem Repair.active (z : Repair bank h f visits vol) (thin : W ≤ 13*radius n) :
    traffic f visits vol ≤ f * (2400001*units n 2) := by
  have c := z.charges
  have v := linear_item thin
  have pos : 1 ≤ units n 2 :=
    Nat.mul_pos (Nat.pow_pos (by unfold Model.logScale; omega)) (radius_pos n)
  have u := Nat.mul_le_mul_left f (show 3*itemMax W+5+1 ≤ 2400001*units n 2 by omega)
  rw [Nat.mul_add f _ 1,Nat.mul_one,Nat.mul_add f _ 5] at u
  rw [Nat.mul_add f _ 3] at c
  rw [traffic]; split <;> omega

end Reach.Tape
