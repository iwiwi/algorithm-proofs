module

public import Sorting.Flock

@[expose] public section

/-!
# Cancellation of the shared linear cost on every branch
-/

namespace Sorting
noncomputable section
open Finset

def delta {I : Type} (u : Finset I) (y z : I → Span) (B θ : ℝ) :=
  ∑ i ∈ u, ((z i).fee B θ - (y i).fee B θ)

namespace Jitter
variable {I α : Type}

def rate (a : I → Bool) (dir : Bool) (u : Finset I) :=
  ∑ i ∈ u, agrees dir (a i)
def totalSlope (y : I → Span) (a : I → Bool) (u : Finset I) :=
  ∑ i ∈ u, slope (y i) (a i)
def cutAll (y : I → Span) (t : Span) (a : I → Bool) := fun i => clip (y i) t (a i)

structure Ready (s : Span) (ν : ℝ) (dir : Bool) (u : Finset I) (y : I → Span) : Prop where
  unit : ∀ i ∈ u, (y i).Within 1
  cross : ∀ i ∈ u, Cross ν dir s (y i)

variable {R K m i d e : ℕ} {g b B θ ν q U v : ℝ} {s t z : Span}
  {u : Finset I} {y : I → Span} {a : I → Bool} {dir : Bool}
  {w : Finset α} {p : α → ℝ} {D : ℕ → ℝ}

theorem rate_bounds (a : I → Bool) (dir : Bool) (u : Finset I) :
    0 ≤ rate a dir u ∧ rate a dir u ≤ u.card := by
  unfold rate agrees
  rw [sum_boole]
  exact ⟨Nat.cast_nonneg _,Nat.cast_le.mpr (card_filter_le _ _)⟩

theorem Ready.fine (h : Ready s ν dir u y) (hs : Rules R K m g b B θ ν q)
    (hm : u.card = m) (hc : Coarse R g b U w p s d)
    (hd : ∀ j < K, In01 (D j)) (a : I → Bool) :
    Tiltable s K (amplitude R m) (q*rate a dir u) (totalSlope y a u) D := by
  obtain ⟨hl,hu⟩ := rate_bounds a dir u
  rw [hm] at hu
  have hq := hs.bias.le.trans hs.order
  refine ⟨hs.kp,mul_nonneg hq hl,?_,?_,hs.tilt,hd⟩
  · apply (mul_le_mul hs.limit hu hl (hq.trans hs.limit)).trans
    rw [amplitude,le_div_iff₀ hs.rpos]
    linarith only [mul_le_mul_of_nonneg_right hs.scale (Nat.cast_nonneg (α := ℝ) m),
      Nat.cast_nonneg (α := ℝ) m]
  · have he : |totalSlope y a u| ≤ (m:ℝ)*20000 := by
      unfold totalSlope
      rw [← hm]
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_size fun i hi => slope_cap (h.cross i hi).len _)
    apply (mul_le_mul he (hs.tight hc) s.pos.le (by positivity)).trans
    rw [amplitude,← mul_div_assoc,mul_one,mul_comm (m:ℝ)]

theorem Ready.log_cost (h : Ready s ν dir u y) (hs : Rules R K m g b B θ ν q)
    (hm : u.card = m) (ht : At ν v s t) (a : I → Bool) :
    ((m:ℝ)+delta u y (cutAll y t a) B θ)*Real.log 2 ≤
      totalSlope y a u * (v-s.mid) + ν*(2*rate a dir u-m) + m*(ν/8) := by
  have he := sum_le_sum (s := u) fun i hi =>
    (h.cross i hi).charge ht (a i) (h.unit i hi) hs.nn hs.tp (by linarith only [hs.small]) hs.tax
  simp only [← sum_mul,← mul_sum,sum_sub_distrib,sum_add_distrib,sum_const,
    nsmul_eq_mul,hm,mul_one] at he
  unfold delta cutAll totalSlope rate
  rw [sum_sub_distrib]
  linarith only [he]

theorem combined (h : Ready s ν dir u y) (hs : Rules R K m g b B θ ν q)
    (hm : u.card = m) (hc : Coarse R g b U w p s d) (hz : z.Within 1) (hz' : z.len = U)
    (hl : (d:ℝ)+lg s.len-lg U ≤ 2*(b*g^10))
    (hv : 2*ν ≤ q*mean K D) (hi : 0 ≤ D i)
    (hf : Fine s K (amplitude R m) (q*rate a dir u) (totalSlope y a u) D i t e) :
    (d:ℝ) + m + e + delta u y (cutAll y t a) B θ + t.fee B θ - z.fee B θ ≤
      2*q*(rate a dir u*D i) - ν*m/2 := by
  obtain ⟨ht,hw⟩ := hs.at_node hc hf
  have hp := hs.long_bill (hc.inside.inner ht.inside) hw hl
  have hy := hz.base hs.nn hs.tp
  rw [hz'] at hy
  have hn := (rate_bounds a dir u).1
  have hr := mul_le_mul_of_nonneg_right hv hn
  have hm' := h.log_cost hs hm ht a
  have hpos := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hh := mul_le_mul_of_nonneg_right hy hpos.le
  have he := mul_le_mul_of_nonneg_right ln2_half
    (mul_nonneg (hs.bias.le.trans hs.order) (mul_nonneg hn hi))
  have he' := mul_le_mul_of_nonneg_right Box.ln2_le
    (mul_nonneg hs.bias.le (Nat.cast_nonneg (α := ℝ) m))
  apply (mul_le_mul_iff_of_pos_right hpos).mp
  rw [Span.fee_eq t]
  linarith only [hp,hh,hr,hm',he,he',hf.charge,
    mul_nonneg hs.bias.le (Nat.cast_nonneg (α := ℝ) m)]

end Jitter
end
end Sorting
