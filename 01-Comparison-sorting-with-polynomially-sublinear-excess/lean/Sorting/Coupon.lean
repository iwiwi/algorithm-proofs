module

public import Sorting.Hits

@[expose] public section

/-!
# The cost of producing a requested endpoint
-/

namespace Sorting.Tourney
noncomputable section
open Finset
open scoped Classical

structure Budget (J : ℕ) (B θ a δ η : ℝ) (fresh : Bool) : Prop where
  nn : 0 ≤ B
  tp : 0 ≤ θ
  tiny : θ*H ≤ 1
  small : θ ≤ 1
  jp : 0 < J
  pay : 0 < a
  cap : a*size J ≤ 1/2
  shift : 4*a*((J:ℝ)+1) ≤ δ
  lip : 1/(2*δ) ≤ (size (8*J):ℝ)
  finance : 10*(H+3*K)*θ*B + 12*a^2 + 20*η ≤ a*credit fresh/2

def adjust (L B θ : ℝ) := B*(1/L)^θ

variable {α : Type}

def Hit (s : Finset α) (f : α → ℝ) (δ L : ℝ) (t : Span) :=
  t.lo = 0 ∧ ∃ i ∈ s, |2*t.hi-L*f i| ≤ 4*δ*L
def coupon (s : Finset α) (f : α → ℝ) (δ L a : ℝ) (t : Span) :=
  if Hit s f δ L t then a else 0

variable {J : ℕ} {fresh : Bool} {L B θ a δ η : ℝ} {s : Finset α} {f : α → ℝ} {y t : Span}

theorem Garden.support (h : Garden s f δ fresh) (hb : Budget J B θ a δ η fresh) (hl : 0 < L) :
    Supports J (coupon s f δ L a) L a h.reward := by
  have hn (t) : 0 ≤ coupon s f δ L a t := by
    unfold coupon;split
    · exact hb.pay.le
    · exact le_rfl
  refine ⟨hn,?_⟩
  intro x hx t ht he
  by_cases hv : 0 < h.reward x
  · obtain ⟨i,hi,hh⟩ := h.nearby hv
    have hh' : Hit s f δ L t := by
      refine ⟨ht,i,hi,?_⟩
      rw [← sub_add_sub_cancel (2*t.hi) (L*x)]
      apply (abs_add_le _ _).trans
      rw [← mul_sub,abs_mul,abs_of_pos hl]
      linarith only [he,mul_le_mul_of_nonneg_left hh hl.le,
        mul_le_mul_of_nonneg_right hb.shift hl.le,mul_pos h.pos hl]
    rw [coupon,ite_eq_left hh']
    exact mul_le_of_le_one_right hb.pay.le (h.test.unit x hx).2
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hb.pay.le (le_of_not_gt hv)) (hn t)

theorem adjust_eq (t : Span) (hl : 0 < L) (B θ : ℝ) :
    t.price L (adjust L B θ) θ = t.fee B θ := by
  unfold Span.fee Span.price adjust
  rw [mul_assoc,← Real.mul_rpow (one_div_pos.mpr hl).le (div_pos hl t.pos).le,
    show 1/L * (L/t.len) = 1/t.len by field_simp]

theorem Budget.adj (h : Budget J B θ a δ η fresh) (hl : 1/10 ≤ L) (hu : L ≤ 1) :
    0 ≤ adjust L B θ ∧ adjust L B θ ≤ 10*B := by
  have hp : 0 < L := by linarith
  have he : 1/L ≤ 10 := (div_le_iff₀ hp).mpr (by linarith)
  have hh := (Real.rpow_le_self_of_one_le ((one_le_div hp).mpr hu) h.small).trans he
  exact ⟨mul_nonneg h.nn (Real.rpow_pos_of_pos (one_div_pos.mpr hp) _).le,
    (mul_le_mul_of_nonneg_left hh h.nn).trans_eq (mul_comm _ _)⟩

theorem Budget.gross_bound (h : Budget J B θ a δ η fresh) (hl : 1/10 ≤ L) (hu : L ≤ 1) :
    gross L (adjust L B θ) θ a J - a*size J*credit fresh ≤
      (size J:ℝ) * (lg L + adjust L B θ - 20*η - a*credit fresh/2) := by
  have hh := (h.adj hl hu).2
  have ht := h.tp
  have hp := Hpos
  have hk := Kpos
  have h₁ := mul_le_mul_of_nonneg_left hh (show 0 ≤ (H+3*K)*θ from mul_nonneg (add_pos hp (mul_pos (by norm_num) hk)).le ht)
  have he : (H+3*K)*θ*adjust L B θ + 12*a^2 + 20*η ≤ a*credit fresh/2 := by
    linarith only [h₁,h.finance]
  unfold gross
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) (size J))]

theorem Budget.enlarge (h : Budget J B θ a δ η fresh)
    (hw : 1/10 ≤ y.len) (hl : y.len ≤ L) (he : L-y.len ≤ η) :
    lg L + adjust L B θ - 20*η ≤ y.fee B θ := by
  have hp := y.pos.trans_le hl
  have hn := (sub_nonneg.mpr hl).trans he
  have hh : 2^(0:ℕ)*L ≤ (1+10*η)*y.len := by
    rw [pow_zero,one_mul]
    linarith only [he,mul_le_mul_of_nonneg_left hw hn]
  have hv := cost_plus y.pos hp hh (by positivity)
  have ht := Real.rpow_le_rpow (one_div_pos.mpr hp).le
    (one_div_le_one_div_of_le y.pos hl) h.tp
  rw [Nat.cast_zero] at hv
  unfold Span.fee Span.price adjust
  linarith only [hv,mul_le_mul_of_nonneg_left ht h.nn]

end
end Sorting.Tourney
