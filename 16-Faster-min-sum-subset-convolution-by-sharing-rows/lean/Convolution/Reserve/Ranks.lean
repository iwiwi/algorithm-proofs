module

public import Convolution.Reserve.Pattern

@[expose] public section
set_option autoImplicit false

/-! Two exact bounds on the number of three-colorings of prescribed ranks. -/

namespace MSSC.Reserve

def ways (a b c : Nat) := binom (a+b+c) (a+b) * binom (a+b) a

theorem ways_pos (a b c : Nat) : 0 < ways a b c :=
  Nat.mul_pos (binom_pos (Nat.le_add_right ..)) (binom_pos (Nat.le_add_right ..))

theorem fac_pair (a b : Nat) : binom (a+b) a * (fac a * fac b) = fac (a+b) := by
  simpa only [Nat.add_sub_cancel_left] using binom_fac (Nat.le_add_right a b)

theorem fac_ways (a b c : Nat) : ways a b c*(fac a*fac b*fac c) = fac (a+b+c) := by
  rw [ways, Nat.mul_assoc,← Nat.mul_assoc (binom (a+b) a),fac_pair,fac_pair]

theorem ways_last (a b c : Nat) : ways a b c = binom (a+b+c) c * binom (a+b) a := by
  have h : binom (a+b+c) (a+b) = binom (a+b+c) c := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (fac_pos (a+b)) (fac_pos c))
    rw [fac_pair,Nat.mul_comm (fac (a+b)),Nat.add_comm (a+b),fac_pair]
  rw [ways,h]

theorem ways_swap (a b c : Nat) : ways a b c = ways b a c := by
  apply Nat.eq_of_mul_eq_mul_right
    (Nat.mul_pos (Nat.mul_pos (fac_pos a) (fac_pos b)) (fac_pos c))
  rw [fac_ways,Nat.mul_comm (fac a),fac_ways,Nat.add_comm a]

theorem ways_rotate (a b c : Nat) : ways a b c = ways b c a := by
  apply Nat.eq_of_mul_eq_mul_right
    (Nat.mul_pos (Nat.mul_pos (fac_pos a) (fac_pos b)) (fac_pos c))
  rw [fac_ways,show fac a*fac b*fac c = fac b*fac c*fac a by ac_rfl,
    fac_ways, Nat.add_assoc,Nat.add_comm a]

theorem ways_le (a b c : Nat) : ways a b c ≤ 3^(a+b+c) := by
  rw [ways_last]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (binom_le ..))
  simpa using binom_parts (show (a+b)+c=a+b+c from rfl) 2 1

variable {a b c : Nat}

theorem bin_top (a b r : Nat) :
    binom ((a+b)*r) (a*r) * (a^a*b^b)^r ≤ ((a+b)^(a+b))^r := by
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul]
  simpa only [Nat.mul_comm (b^(b*r)), Nat.add_comm b a]
    using binom_parts (show b*r+a*r=(a+b)*r by rw [Nat.add_mul,Nat.add_comm]) b a

theorem mode_at (a r : Nat) (hb : 0 < b) :
    mode ((a+b)*r) b a = a*r := by
  unfold mode
  have p : 0 < b+a := by omega
  apply Nat.le_antisymm
  · apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul p).mpr
    rw [Nat.mul_succ,Nat.succ_mul,show a*((a+b)*r)=a*r*(b+a) by rw [Nat.add_comm b]; ac_rfl]
    omega
  · apply (Nat.le_div_iff_mul_le p).mpr
    rw [Nat.mul_succ,show a*r*(b+a)=a*((a+b)*r) by rw [Nat.add_comm b]; ac_rfl]
    exact Nat.le_add_right ..

theorem bin_floor (a r : Nat) (hb : 0 < b) :
    ((a+b)^(a+b))^r ≤ ((a+b)*r+1)*(binom ((a+b)*r) (a*r)*(a^a*b^b)^r) := by
  have h := mode_mass hb ((a+b)*r) a
  rw [mode_at a r hb, Nat.add_comm b a, Nat.add_mul, Nat.add_sub_cancel_left,
    Nat.mul_comm (b^(b*r))] at h
  rw [← Nat.pow_mul,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,Nat.add_mul]
  exact h

theorem tri_top (a b c r : Nat) :
    ways (a*r) (b*r) (c*r) * (a^a*b^b*c^c)^r ≤ ((a+b+c)^(a+b+c))^r := by
  have h := bin_top (a+b) c r
  have g := bin_top a b r
  rw [Nat.mul_pow] at h
  unfold ways
  rw [← Nat.add_mul,← Nat.add_mul,Nat.mul_pow (a^a*b^b),Nat.mul_assoc,
    ← Nat.mul_assoc (binom ((a+b)*r) (a*r))]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ g)) h

theorem tri_floor (a b c r : Nat) (hb : 0 < b) (hc : 0 < c) :
    ((a+b+c)^(a+b+c))^r ≤ ((a+b+c)*r+1)^2 *
      (ways (a*r) (b*r) (c*r) * (a^a*b^b*c^c)^r) := by
  have h := bin_floor (a+b) r hc
  have g := bin_floor a r hb
  have t := Nat.le_trans g (Nat.mul_le_mul_right _
    (Nat.succ_le_succ (Nat.mul_le_mul_right r (Nat.le_add_right (a+b) c))))
  rw [Nat.mul_pow] at h
  apply Nat.le_trans h
  apply Nat.le_trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ t)))
  simp only [Nat.succ_eq_add_one]
  rw [ways,← Nat.add_mul,← Nat.add_mul,Nat.mul_pow (a^a*b^b),Nat.pow_two]
  exact Nat.le_of_eq (by ac_rfl)

end MSSC.Reserve
