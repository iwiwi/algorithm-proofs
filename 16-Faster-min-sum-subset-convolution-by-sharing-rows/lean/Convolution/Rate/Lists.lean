module

public import Convolution.Rate.Dense
public import Convolution.Rate.Factors

@[expose] public section
set_option autoImplicit false

namespace MSSC

def factorPrice (v : Factors) : Price :=
  ⟨Six.block v.gross 1, ⟨2*v.left,2*v.right,2*v.absent,1,1,1⟩⟩
def sidePrice : Price := ⟨Six.block 5 2, Six.block 2 1⟩
def frontPrice : Price := ⟨Six.block 3 1, Six.block 1 1⟩
def lowPrice : Price := ⟨⟨2,2,2,2,2,1⟩, Six.block 1 1⟩
def fixedPrice (a b : Nat) : Price :=
  ⟨⟨2,2,2,4*(a+b),4*(a+b),a+b⟩,⟨1,1,1,b,b,a⟩⟩

namespace Profile
variable (t : Profile)

def scale (v : Factors) := 2^t.m*v.weight t.A t.B t.C

theorem scale_pos {v : Factors} (h : 0 < v.left ∧ 0 < v.right ∧ 0 < v.absent) :
    0 < t.scale v :=
  Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos
    (Nat.mul_pos (Nat.pow_pos h.1) (Nat.pow_pos h.2.1)) (Nat.pow_pos h.2.2))

theorem factor_fee (v : Factors) :
    Charge t (v.gross^t.m) (t.scale v) (factorPrice v) := by
  unfold Charge
  simp only [factorPrice,Six.block_cost]
  simp only [scale,Factors.weight,Six.cost,Nat.mul_pow,Nat.one_pow,Nat.mul_one,
    show 2^t.m = 2^t.A*2^t.B*2^t.C by rw [m,p,Nat.pow_add,Nat.pow_add]]
  exact Nat.le_of_eq (by ac_rfl)

theorem side_fee : Charge t (5^t.m*2^t.d) (2^t.m) sidePrice := by
  unfold Charge sidePrice
  rw [Six.block_cost,Six.block_cost,Nat.one_pow,Nat.mul_one,Nat.mul_comm]
  exact Nat.le_refl _

theorem front_fee : Charge t (3^t.m) 1 frontPrice := by
  unfold Charge frontPrice
  simp only [Six.block_cost,Nat.one_pow,Nat.mul_one,Nat.one_mul,Nat.le_refl]

theorem low_fee : Charge t (2^t.m*2^t.k) 1 lowPrice := by
  unfold Charge
  simp only [lowPrice,Six.block_cost]
  simp only [Six.cost,Nat.one_pow,Nat.mul_one,Nat.one_mul,m,p,k,Nat.pow_add]
  exact Nat.le_refl _

theorem fixed_fee (a b : Nat) :
    Charge t (2^t.m * (binom t.d t.k * 2^t.k) * 2^t.k) 1 (fixedPrice a b) := by
  have h := binom_parts (show t.z+t.k=t.d by unfold d; omega) a b
  unfold Charge
  simp only [fixedPrice,Six.cost,Nat.one_pow,Nat.mul_one,Nat.one_mul]
  have hm := Nat.mul_le_mul_left (2^t.m * 2^t.k * 2^t.k) h
  unfold m p d k at hm ⊢
  simp only [Nat.pow_add,Nat.mul_pow] at hm ⊢
  rw [show 4=2*2 by decide,Nat.mul_pow 2 2,Nat.mul_pow 2 2]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans hm (Nat.le_of_eq (by ac_rfl)))

end Profile
end MSSC
