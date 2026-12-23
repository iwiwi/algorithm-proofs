module

public import Convolution.ProbeCost
public import Convolution.Fixed.CodeCost

@[expose] public section
set_option autoImplicit false

/-!
Combine the rank-specific estimates. The nominal width e
may run from zero to the entropy bound floor(log2 K). The extra bits cover the polynomial
factors needed by the successive prime moduli.
-/

namespace MSSC
namespace SplitPlan
variable (x : SplitPlan) {e : Nat}

theorem small (he : e ≤ x.k) : 2^(e-x.s) ≤ SplitPlan.budget x :=
  Nat.le_trans (Nat.pow_le_pow_right (by decide)
    (Nat.le_trans (Nat.sub_le e x.s) (Nat.le_trans he x.k_d)))
    (Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))) x.front_le)

theorem square : 2^x.k * 2^x.d ≤ SplitPlan.budget x := by
  rw [Nat.mul_comm]
  have h := x.low
  rw [Nat.mul_assoc] at h
  exact Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))) h

theorem product (he : e ≤ x.k) (w : Nat) :
    (selected x.m x.B (e-x.s) (matrix x.m (e-x.s))).length * area x.d (e+w) ≤
      ((x.m+2)*(SplitPlan.budget x)) * 2^w := by
  let a := 2^x.d * 2^e
  have h₁ : (useful x.m x.B).length * a ≤ 2^(e-x.s) * (SplitPlan.budget x) := by
    rw [useful_card]
    change x.rowCount * a ≤ _
    have hv : 2^e ≤ 2^(e-x.s) * 2^x.s := by
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hv))
    apply Nat.le_trans _ (Nat.mul_le_mul_left _ x.dense)
    exact Nat.le_of_eq (by unfold rowCount; ac_rfl)
  have h₂ : 2^x.m * a ≤ (SplitPlan.budget x) := by
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) he)))
    simpa only [Nat.mul_assoc] using x.low
  have hh : (selected x.m x.B (e-x.s) (matrix x.m (e-x.s))).length * a ≤ (x.m+2)*(SplitPlan.budget x) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^(e-x.s) from Nat.pow_pos (by decide))
    rw [← Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_right _ (matrix_leaders ..))
    rw [Nat.add_mul,Nat.mul_assoc (2^(e-x.s)) ((x.m+1)*2^x.m),Nat.mul_assoc (x.m+1) (2^x.m)]
    apply Nat.le_trans (Nat.add_le_add h₁ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left (x.m+1) h₂)))
    exact Nat.le_of_eq (by grind)
  rw [area,Nat.pow_add]
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ hh)
  exact Nat.le_of_eq (by unfold a; ac_rfl)

theorem parts_fixed :
    (parts x.d x.k).length * 2^x.k * 2^x.m ≤ SplitPlan.budget x := by
  rw [parts_card,Nat.mul_comm _ (2^x.m),← Nat.mul_assoc]
  exact x.fixed

theorem parts_cost (he : e ≤ x.k) :
    (others (e-x.s)).length * (parts x.d x.k).length ≤ SplitPlan.budget x := by
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans (others_le _)
    (Nat.pow_le_pow_right (by decide) (Nat.le_trans (Nat.sub_le ..) he))))
  rw [Nat.mul_comm]
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))) x.parts_fixed

theorem short_bound (t : Nat) :
    mass (others t) (fun v => (shortlist (shift (matrix x.m t) v) x.A x.B).length) *
      x.bias.leftFactors.weight x.A x.B x.C ≤ volumeSum x.bias.leftFactors t (matrix x.m t) := by
  rw [volumeSum,← mass_mul_right]
  apply mass_le
  intro v _
  exact shortlist_bound x ((shift_length ..).trans (matrix_length ..))

theorem left_lists (he : e ≤ x.capacity) :
    mass (others (e-x.s)) (fun v =>
      (shortlist (shift (matrix x.m (e-x.s)) v) x.A x.B).length * (chosen x.d x.k x.x).length) ≤
      (x.m+1)*SplitPlan.budget x := by
  by_cases hh : x.s ≤ e
  · have hp : 2^(e-x.s)*2^x.s ≤ x.choices := by
      rw [Nat.pow_sub_mul_pow _ hh]
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide) he) x.capacity_lo
    let t := e-x.s
    let z := matrix x.m t
    let b := mass (others t) (fun v => (shortlist (shift z v) x.A x.B).length)
    let w := x.bias.leftFactors.weight x.A x.B x.C
    rw [mass_mul_right,chosen_card]
    apply Nat.le_of_mul_le_mul_right _ (show 0 < x.scale x.bias.leftFactors * 2^x.s from
      Nat.mul_pos (x.scale_pos x.left_pos) (Nat.pow_pos (by decide)))
    calc
      b*x.suffixCount*(x.scale x.bias.leftFactors * 2^x.s) =
          2^x.m*(b*w)*(x.suffixCount*2^x.s) := by unfold scale w; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (x.short_bound t))
      _ ≤ _ := Nat.mul_le_mul_right _ (matrix_volume x.bias.leftFactors ..)
      _ = (x.m+1)*(x.bias.leftFactors.gross^x.m * x.suffixCount * (2^t*2^x.s)) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_trans (Nat.mul_le_mul_left _ hp) x.left)
      _ = _ := by unfold scale; ac_rfl
  · simp [Nat.sub_eq_zero_of_le (by omega : e ≤ x.s),others,cube,draws,zeros]

theorem right_lists (he : e ≤ x.capacity) :
    rightSum (e-x.s) (matrix x.m (e-x.s)) * 2^x.d ≤ (x.m+1)*SplitPlan.budget x := by
  by_cases hh : x.s ≤ e
  · have hp : 2^(e-x.s)*2^x.s ≤ x.choices := by
      rw [Nat.pow_sub_mul_pow _ hh]
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide) he) x.capacity_lo
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^x.m * 2^x.s from
      Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
    calc
      _ = (2^x.m * rightSum (e-x.s) (matrix x.m (e-x.s))) * (2^x.d*2^x.s) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (matrix_right ..)
      _ = (x.m+1) * (5^x.m * 2^x.d * (2^(e-x.s)*2^x.s)) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_trans (Nat.mul_le_mul_left _ hp) x.right)
      _ = _ := by ac_rfl
  · simp [Nat.sub_eq_zero_of_le (by omega : e ≤ x.s),rightSum,others,cube,draws,zeros]

theorem fixed_lists (he : e ≤ x.k) :
    (chosen x.d x.k x.x).length * fixedSum x.m (e-x.s) (matrix x.m (e-x.s)) ≤ (x.m+1)*SplitPlan.budget x := by
  apply Nat.le_trans (Nat.mul_le_mul (chosen_le ..) (matrix_fix ..))
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_trans (Nat.sub_le e x.s) he)
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hp))
  apply Nat.le_trans _ (Nat.mul_le_mul_left (x.m+1) x.parts_fixed)
  exact Nat.le_of_eq (by ac_rfl)

theorem moving (e : Nat) :
    volumeSum x.bias.moveFactors (e-x.s) (matrix x.m (e-x.s)) * x.suffixCount ≤
      (x.m+1) * SplitPlan.budget x * 2^e * x.bias.moveFactors.weight x.A x.B x.C := by
  by_cases hh : x.s ≤ e
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^x.m from Nat.pow_pos (by decide))
    rw [← Nat.mul_assoc]
    calc
      _ ≤ _ := Nat.mul_le_mul_right _ (matrix_volume x.bias.moveFactors ..)
      _ = ((x.m+1) * 2^(e-x.s))*(x.bias.moveFactors.gross^x.m * x.suffixCount) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ x.phase
      _ = _ := by
        conv => rhs; rw [← Nat.pow_sub_mul_pow 2 hh]
        ac_rfl
  · simp [Nat.sub_eq_zero_of_le (by omega : e ≤ x.s),volumeSum,others,cube,draws,zeros]

end SplitPlan
end MSSC
