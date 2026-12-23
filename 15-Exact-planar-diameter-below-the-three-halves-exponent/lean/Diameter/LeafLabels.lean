module

public import Diameter.LeafOffer
public import Diameter.LabelTable

@[expose] public section

/-!
# Sparse label queries inside a tiny piece

One row per target suffices for a profile, including repeated labels.
Absent labels incur the same penalty on every target.
-/

namespace Diameter.Tiny.Data

open Names Meter

variable {V U : Type} [Inhabited V] {d : Data V} {t z R : Nat}
    (s : Sheet U) (bonus : Reward V) (p : d.points ≠ []) (q : d.ports ≠ [])
    (size : d.Size z t R)

def entry (d : Data V) (s : Sheet U) (i : Nat) (bonus : Reward V) (y : V) :
    Meter Labels.Entry :=
  let c := bonus.label y
  let a := d.maximum s i none 0 (bonus.atLabel c)
  ⟨(c,a.out),a.work+5⟩

def packed (d : Data V) (s : Sheet U) (i : Nat) (bonus : Reward V) :=
  let base := d.maximum s i none 0 bonus
  let ys := batch d.points (d.entry s i bonus)
  (Labels.build (base.out-bonus.penalty) ys.out).add (base.work+ys.work+7)

def packedFee (z t : Nat) :=
  maximumFee z t + (1+(2+(maximumFee z t+5))*z)+7+Labels.buildFee z

include p in
theorem absent (i c : Nat) (no : ∀ y ∈ d.points, bonus.label y ≠ c) :
    (d.maximum s i none 0 (bonus.atLabel c)).out =
    (d.maximum s i none 0 bonus).out-bonus.penalty := by
  let a := d.maximum s i none 0 (bonus.atLabel c)
  let b := d.maximum s i none 0 bonus
  have same (y : V) (m : y ∈ d.points) :
      (d.offer s i none 0 (bonus.atLabel c) y).out =
      (d.offer s i none 0 bonus y).out-bonus.penalty := by
    simp [offer,Reward.at_value,Reward.discount,no y m]
  have eq (Z : Int) : Z ≤ a.out ↔ Z+bonus.penalty ≤ b.out := by
    unfold a b maximum
    rw [highest_spec _ _ p,highest_spec _ _ p]
    apply exists_congr
    intro y
    apply and_congr_right
    intro m
    rw [same y m]
    omega
  have := eq a.out
  have := eq (b.out-bonus.penalty)
  change a.out = b.out-_
  omega

include p size in
theorem packed_spec (i c : Nat) :
    let a := Labels.get (d.packed s i bonus).out c
    a.out = (d.maximum s i none 0 (bonus.atLabel c)).out ∧ a.work ≤ Labels.fee z := by
  let t := batch d.points (d.entry s i bonus)
  have h : t.out.length ≤ z := by rw [batch_length];exact size.points
  apply Labels.serves _ (fun j => (d.maximum s i none 0 (bonus.atLabel j)).out) h
  · intro x m
    obtain ⟨y,_,rfl⟩ := (batch_mem _).mp m
    rfl
  intro j no
  exact absent s bonus p _ _ (fun y hy => no _ ((batch_mem _).mpr ⟨y,hy,rfl⟩))

include p q size in
theorem packed_work (i : Nat) : (d.packed s i bonus).work ≤ packedFee z t := by
  have h : (batch d.points (d.entry s i bonus)).out.length ≤ z := by
    rw [batch_length];exact size.points
  have u (x : V) (_ : x ∈ d.points) : (d.entry s i bonus x).work ≤ maximumFee z t+5 :=
    Nat.add_le_add_right (maximum_work s _ p q size _ _ _) 5
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (maximum_work s _ p q size _ _ _)
    (Nat.le_trans (batch_cost u) (Nat.add_le_add_left (Nat.mul_le_mul_left _ size.points) _))) _)
    (Labels.charge _ h)

end Diameter.Tiny.Data
