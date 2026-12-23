module

public import Convolution.Ultra.Witness

@[expose] public section
set_option autoImplicit false

/-! The precision threshold makes the old overhead polynomial in
n alone. Above the threshold both meters use the input length. -/

namespace MSSC.Ultra

open Heavy

def meter (n b : Nat) := if threshold n ≤ b then 0 else pace n
def scale (x n b : Nat) := if threshold n ≤ b then 2^n else quotient x n + 1
def workRate := scale 280873500
def peak := scale 257998900

theorem cube_scale {x : Nat} (hx : 200000000 ≤ x) (n b : Nat) : 2^n ≤ scale x n b := by
  unfold scale
  split
  · exact Nat.le_refl _
  · apply Nat.le_succ_of_le
    apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left hx _

theorem time_scale (n b : Nat) : meter n b+1 ≤ 32*workRate n b := by
  apply Nat.le_trans _ (Nat.le_mul_of_pos_left _ (by decide : 0 < 32))
  unfold meter workRate scale
  split
  · exact Nat.pow_pos (by decide)
  · apply Nat.add_le_add_right
    exact Nat.le_trans (Nat.div_le_self ..)
      (Nat.div_le_div_right (Nat.pow_le_pow_left (by decide : 280873497 ≤ 280873500) _))

theorem space_scale (n b : Nat) : 32 ≤ 32 * peak n b :=
  Nat.le_mul_of_pos_right _ (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) (cube_scale (by decide) n b))

theorem polynomial {n b : Nat} (h : ¬ threshold n ≤ b) :
    n+bits (b+1)+2 ≤ (n+2)^2 := by
  have q := bits_mono (show b+1 ≤ 2^(n*n+3*n) from Nat.lt_of_not_ge h)
  rw [bits,bits,Nat.log2_two_pow] at q
  rw [Nat.pow_two,Nat.add_mul,Nat.mul_add]
  unfold bits
  omega

theorem enlarged (d e n b x a : Nat)
    (h : a ≤ (n+bits (b+1)+2)^d*((b+1)*x)) (hu : ¬ threshold n ≤ b) (he : 2*d ≤ e) :
    a ≤ (n+2)^e*((b+1)*x) := by
  apply Nat.le_trans h
  apply Nat.mul_le_mul_right
  apply Nat.le_trans (Nat.pow_le_pow_left (polynomial hu) d)
  rw [← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by omega) he

theorem wide {d e n b a : Nat} (h : a ≤ (n+2)^d*((b+1)*2^n)) (he : 5+d ≤ e) :
    32*a ≤ (n+2)^e*((b+1)*2^n) := by
  apply Nat.le_trans (Nat.mul_le_mul_left _ h)
  rw [← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  apply Nat.le_trans _ (Nat.pow_le_pow_right (by omega : 0 < n+2) he)
  rw [Nat.pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega : 2 ≤ n+2) 5)

theorem total_bound (d e : Nat) :
    ∃ k, ∀ n b a s f : Nat,
      2^n ≤ s → f ≤ 32*s → f*a ≤ (n+2)^d*((b+1)*s) →
      f*(2+(n+2)^e*((b+1)+1)+1+(a+1)+1) + 2*2^n*(n+b+2) ≤ (n+2)^k*((b+1)*s) := by
  have v := (Poly.base (fun n : Nat => n)).add (.const 2)
  have c := (Poly.const 5).add ((v.pow e).mul (.const 2))
  obtain ⟨k,hk⟩ := ((v.pow d).add ((Poly.const 32).mul c)).add ((Poly.const 2).mul v)
  refine ⟨k,?_⟩
  intro n b a s f hs hf ha
  let g := 5+(n+2)^e*2
  have c₁ : 2+(n+2)^e*((b+1)+1)+1+(a+1)+1 ≤ a+g*(b+1) := by
    have := Nat.mul_le_mul_left ((n+2)^e) (show (b+1)+1 ≤ 2*(b+1) by omega)
    unfold g
    rw [Nat.add_mul,Nat.mul_assoc]
    omega
  have c₂ : f*(g*(b+1)) ≤ 32*g*((b+1)*s) := by
    apply Nat.le_trans (Nat.mul_le_mul_right _ hf)
    exact Nat.le_of_eq (by ac_rfl)
  have c₃ : 2*2^n*(n+b+2) ≤ 2*(n+2)*((b+1)*s) := by
    have h : n+b+2 ≤ (n+2)*(b+1) := by rw [Nat.mul_add,Nat.mul_one,Nat.add_mul]; omega
    apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hs) h)
    exact Nat.le_of_eq (by ac_rfl)
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (hk n))
  rw [Nat.add_mul ( _ + 32*_) (2*_),Nat.add_mul _ (32*_)]
  apply Nat.add_le_add _ c₃
  apply Nat.le_trans (Nat.mul_le_mul_left _ c₁)
  rw [Nat.mul_add]
  exact Nat.add_le_add ha c₂

end MSSC.Ultra
