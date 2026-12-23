module

public import Fast.CPrice

@[expose] public section
namespace Fast.Cascade
open Mat

variable {z y u t : ℕ}

/-- Subdivide each dyadic interval into at most 64 parts. -/
def depth (z : ℕ) := 64*(z.log2+1) + z/2^(z.log2-5)
def stepCost (z : ℕ) := 2^(z+2048*(z.log2+1)*depth z)
def cost (z : ℕ) := 2^(z+262144*(z.log2+1)^2)

theorem fraction (z : ℕ) : z/2^(z.log2-5) < 64 := by
  rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))]
  apply Nat.lt_log2_self.trans_le
  rw [show 64=(2:ℕ)^6 by decide,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem depth_le (z : ℕ) : depth z ≤ 128*(z.log2+1) := by
  have := fraction z
  unfold depth
  omega

theorem decrease (hz : 64 ≤ z) (hy : y+z/32=z) : depth y+1 ≤ depth z := by
  by_cases e : y.log2=z.log2
  · have hm : 5 ≤ z.log2 := (Nat.le_log2 (by omega : z ≠ 0)).mpr (by omega)
    have h : 2^(z.log2-5) ≤ z/32 := by
      rw [Nat.le_div_iff_mul_le (by decide : 0 < 32),show 32 = (2:ℕ)^5 by decide,
        ← pow_add,Nat.sub_add_cancel hm]
      exact Nat.log2_self_le (by omega)
    have hl := Nat.div_le_div_right (c:=2^(z.log2-5))
      (show y+2^(z.log2-5) ≤ z by omega)
    rw [Nat.add_div_right _ (Nat.pow_pos (by decide))] at hl
    unfold depth
    rw [e]
    omega
  have hm := log_mono (show y ≤ z by omega)
  have h := fraction y
  unfold depth
  apply le_trans _ (Nat.le_add_right _ _)
  omega

theorem step_le (z : ℕ) : stepCost z ≤ cost z := by
  apply Nat.pow_le_pow_right (by decide)
  have h := Nat.mul_le_mul_left (2048*(z.log2+1)) (depth_le z)
  exact Nat.add_le_add_left (h.trans (le_of_eq (by ring))) _

theorem base_cost (he : z < 64) {n : ℕ} (hn : n ≤ 2^(2*z)) :
    n*3 ≤ stepCost z := by
  apply (Nat.mul_le_mul hn (by decide : 3 ≤ 2^2)).trans
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have hm : 1 ≤ (z.log2+1)*depth z := Nat.mul_pos (by omega)
    (by unfold depth; exact Nat.add_pos_left (by omega) _)
  rw [mul_assoc 2048]
  omega

theorem step_pay (hz : 64 ≤ z) (hy : y+z/32=z) (ht : t < 2*(2^(2*(z/32))+allowance (2*(z/32)))) :
    price (z/32) t (stepCost y) ≤ stepCost z := by
  have he : 2^(8*(2*(z/32))) ≤ stepCost y := by
    apply Nat.pow_le_pow_right (by decide)
    omega
  apply (price_bound (by omega) (by omega : 2*(z/32) ≤ z) he ht).trans
  unfold stepCost
  rw [← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have h1 := Nat.mul_le_mul_left 2048 (Nat.succ_le_succ (log_mono (show y ≤ z by omega)))
  have h2 := Nat.mul_le_mul_left (2048*(z.log2+1)) (decrease hz hy)
  rw [Nat.mul_succ] at h2
  have h3 := Nat.mul_le_mul_right (depth y) h1
  change 2048*(y.log2+1)*depth y ≤ 2048*(z.log2+1)*depth y at h3
  omega

end Fast.Cascade
