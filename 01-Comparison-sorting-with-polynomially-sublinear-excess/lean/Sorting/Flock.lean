module

public import Sorting.Surcharge

@[expose] public section

/-!
# Parameters for sharing one pivot and the resulting price bounds
-/

namespace Sorting.Jitter
noncomputable section
open Finset

def amplitude (R m : ℕ) : ℝ := 20000*m/R

structure Rules (R K m : ℕ) (g b B θ ν q : ℝ) : Prop where
  big : 100000 ≤ g
  bp : 0 < b
  bound : b*g^12 ≤ 1
  nn : 0 ≤ B
  tp : 0 ≤ θ
  small : θ ≤ 1/24
  bias : 0 < ν
  order : ν ≤ q
  limit : q ≤ b
  tax : 10^12*B*θ ≤ ν
  rp : 1000000 ≤ (R:ℝ)
  kp : 0 < K
  cover : 6*(K:ℝ)*R ≤ g^24
  scale : b*R ≤ 1
  charge : 100*b*g^10 ≤ ν*m
  tilt : 6*amplitude R m ≤ 1/2
  error : (6*amplitude R m+1/K)/R ≤ ν/10000000

variable {R K m i d e : ℕ} {g b B θ ν q U S a : ℝ}
  {D : ℕ → ℝ} {s t y : Span}
  {α : Type} {u : Finset α} {p : α → ℝ}

namespace Rules
variable (h : Rules R K m g b B θ ν q)
include h

theorem gp : 0 < g := by linarith only [h.big]
theorem one : 1 ≤ g := by linarith only [h.big]
theorem vsmall : ν ≤ 1/1000000 := by
  have he : (100000:ℝ)^2 ≤ g^2 := pow_le_pow_left₀ (by norm_num) h.big 2
  have hc := pow_le_pow_right₀ h.one (show 2 ≤ 12 by decide)
  linarith only [mul_le_mul_of_nonneg_left (he.trans hc) h.bp.le,h.bound,h.order,h.limit]
theorem rpos : 0 < (R:ℝ) := by linarith only [h.rp]

theorem bill (ht : t.Within 1) (he : 1 ≤ g^24*t.len) :
    t.tax B θ ≤ b*g^2/4 := by
  apply (ht.polynomial h.nn h.tp h.small h.one he).trans
  have hh : 96*B*θ ≤ b := by linarith only [h.tax,h.order,h.limit,mul_nonneg h.nn h.tp]
  linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg g)]

theorem long_bill (ht : t.Within 1) (he : 1 ≤ g^24*t.len)
    (hc : (d:ℝ)+lg s.len-lg U ≤ 2*(b*g^10)) :
    ((d:ℝ)+lg s.len-lg U + t.tax B θ)*Real.log 2 ≤ ν*m/8 := by
  have hg := h.gp
  have hp := h.bp
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.one (show 2 ≤ 10 by decide)) hp.le
  apply le_trans (mul_le_mul_of_nonneg_right (add_le_add hc (h.bill ht he))
    (Real.log_pos (by norm_num : (1:ℝ) < 2)).le)
  apply (mul_le_of_le_one_right (by positivity) Box.ln2_le).trans
  linarith only [hh,h.charge,mul_nonneg hp.le (pow_pos hg 10).le]

theorem short_bill (hc : Coarse R g b U u p s d) (hy : y.Within 1) (hy' : y.len = U)
    (he : (d:ℝ)+lg s.len-lg U ≤ -(b*g^2)) :
    (d:ℝ)+s.fee B θ-y.fee B θ ≤ -(b*g^2/2) := by
  have hk : (1:ℝ) ≤ K := by exact_mod_cast h.kp
  have hw : 1 ≤ g^24*s.len := by
    have hh := mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α := ℝ) R)
    have hg : 3*(R:ℝ) ≤ g^24 := by
      linarith only [h.cover,hh,Nat.cast_nonneg (α := ℝ) R]
    linarith only [mul_le_mul_of_nonneg_right hg s.pos.le,hc.low]
  have hh := hy.base h.nn h.tp
  rw [hy'] at hh
  rw [Span.fee_eq]
  linarith only [h.bill hc.inside hw,he,hh,mul_nonneg h.bp.le (sq_nonneg g)]

theorem tight (hc : Coarse R g b U u p s d) : s.len ≤ 1/R :=
  (le_div_iff₀ h.rpos).mpr (by linarith only [hc.high])

theorem at_node (hc : Coarse R g b U u p s d) (hf : Fine s K (amplitude R m) a S D i t e) :
    At ν (node s K i) s t ∧ 1 ≤ g^24*t.len := by
  have hp : 0 ≤ 6*amplitude R m+1/K := by unfold amplitude;positivity
  have he := mul_le_mul_of_nonneg_left (h.tight hc) hp
  rw [← mul_div_assoc,mul_one] at he
  have he' := he.trans h.error
  exact ⟨⟨hf.inside,by linarith only [hf.low,he'],by linarith only [hf.high,he']⟩,
    by linarith only [mul_le_mul_of_nonneg_right h.cover t.pos.le,
      mul_le_mul_of_nonneg_left hf.width h.rpos.le,hc.low]⟩

theorem cross (hc : Coarse R g b U u p s d) {dir : Bool}
    (hw : 1/10000 ≤ y.len) (hy : y.Within 1) (he : |s.mid - aim ν dir y| ≤ ν/10000000) :
    Cross ν dir s y :=
  ⟨h.bias,h.vsmall,hw,hy.length,(h.tight hc).trans
    (one_div_le_one_div_of_le (by norm_num) h.rp),he⟩

end Rules
end
end Sorting.Jitter
