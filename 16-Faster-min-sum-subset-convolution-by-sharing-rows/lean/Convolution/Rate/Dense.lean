module

public import Convolution.Rate.Size

@[expose] public section
set_option autoImplicit false

/-! The actual prices of the layer sizes, one cyclic multiplication
and the dense term, with linear cost per cyclic convolution. -/

namespace MSSC

def rowPrice (a b : Nat) : Price :=
  ⟨Six.block (2*(a+b)) 1,⟨a,2*b,a,1,1,1⟩⟩
def cyclePrice : Price :=
  ⟨Six.block 1 2,Six.block 1 1⟩
def rankPrice (x y : Nat) : Price :=
  ⟨⟨1,1,1,x+y,x+y,1⟩,⟨1,1,1,x,y,1⟩⟩
def suffixPrice (x y z : Nat) : Price :=
  ⟨Six.block 1 (x+y+z),⟨1,1,1,x,y,z⟩⟩

namespace Profile
variable (t : Profile)

def cyclicFee := 2^t.d
def denseFee := t.rowCount * t.cyclicFee

theorem rows_fee (a b : Nat) : Charge t t.rowCount 1 (rowPrice a b) := by
  have hb := binom_parts (show (t.A+t.C)+t.B=t.m by unfold m p; omega) a b
  unfold Charge
  simp only [rowPrice,Six.block_cost]
  simp only [Six.cost,Nat.mul_pow,Nat.one_pow,Nat.mul_one,Nat.one_mul]
  rw [rowCount,show t.m-t.B=t.A+t.C by unfold m p; omega,
    show 2^t.m=2^(t.A+t.C)*2^t.B by rw [← Nat.pow_add]; congr 1; unfold m p; omega]
  rw [Nat.pow_add a] at hb
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ hb)
  exact Nat.le_of_eq (by ac_rfl)

theorem cycle_fee : Charge t t.cyclicFee 1 cyclePrice := by
  simp [Charge,cyclicFee,cyclePrice,Six.block_cost]

theorem dense_fee (a b : Nat) :
    Charge t t.denseFee 1 (rowPrice a b ⊙ cyclePrice) :=
  (t.rows_fee a b).mul t.cycle_fee

theorem rank_fee (x y : Nat) : Charge t t.choices 1 (rankPrice x y) := by
  have h := binom_parts (show t.y+t.x=t.k by unfold k; omega) y x
  unfold Charge
  simp only [choices,rankPrice,Six.cost,Nat.one_pow,Nat.mul_one,Nat.one_mul]
  rw [← Nat.pow_add,Nat.add_comm x y,Nat.mul_comm (x^t.x)]
  exact h

theorem suffix_fee (x y z : Nat) : Charge t t.suffixCount 1 (suffixPrice x y z) := by
  have h₁ := binom_parts (show t.z+t.k=t.d by unfold d; omega) z (x+y)
  have h₂ := binom_parts (show t.y+t.x=t.k by unfold k; omega) y x
  rw [Nat.add_comm y x] at h₂
  rw [Nat.add_comm z] at h₁
  unfold Charge
  simp only [suffixCount,choices,suffixPrice,Six.block_cost]
  simp only [Six.cost,Nat.one_pow,Nat.mul_one,Nat.one_mul]
  apply Nat.le_trans _ h₁
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h₂))
  exact Nat.le_of_eq (by ac_rfl)

end Profile
end MSSC
