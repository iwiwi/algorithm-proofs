module

public import Sorting.Pooling.Try

@[expose] public section

/-!
# An explicit target curve and a perturbation certificate

Parameterise by the short length divided by the discounted dyadic length.
This avoids implicit differentiation. All statements below use physical
coordinates and are uniform in the choice of the power of two.
-/

namespace Sorting.Pooling.Pair
noncomputable section

def slopeDen (b u : ℝ) := 2 - (1+b)*u
def longRatio (b u : ℝ) := 2*(u-1)/slopeDen b u

structure Target (b T d w : ℝ) : Prop where
  tp : 0 < T
  bp : 0 < b
  small : b ≤ 1/1000
  dmin : 157*T/100 ≤ d
  dmax : d ≤ 197*T/100
  wmin : d+107*T/100 ≤ w
  wmax : w ≤ 70*T
  curve : (1+b)*w*d = 2*T*(w-d+T)

variable {b u v T d w : ℝ}

theorem den_range (hb : 0 < b) (h : b ≤ 1/1000) (hu : 157/100 ≤ u) (hu' : u ≤ 197/100) :
    28/1000 ≤ slopeDen b u ∧ slopeDen b u ≤ 43/100 := by
  unfold slopeDen
  constructor
  · linarith only [hu',mul_le_mul h hu' (by linarith only [hu]) (by norm_num)]
  · linarith only [hu,mul_nonneg hb.le (show 0 ≤ u by linarith only [hu])]

/-- Both coordinates of the target curve separate parameter values,
so a regular grid in the parameter cannot concentrate in a length cell. -/
theorem longRatio_growth (hb : 0 < b) (h : b ≤ 1/1000) (hu : 157/100 ≤ u) (hv : v ≤ 197/100)
    (he : u ≤ v) :
    10*(v-u) ≤ longRatio b v - longRatio b u ∧ longRatio b v - longRatio b u ≤ 2600*(v-u) := by
  obtain ⟨h₁,h₂⟩ := den_range hb h hu (he.trans hv)
  obtain ⟨h₃,h₄⟩ := den_range hb h (hu.trans he) hv
  have p₁ : 0 < slopeDen b u := by linarith
  have p₂ : 0 < slopeDen b v := by linarith
  have hp := mul_pos p₁ p₂
  have hlow := mul_le_mul h₁ h₃ (by norm_num) p₁.le
  have hhigh := mul_le_mul h₂ h₄ p₂.le (by norm_num)
  have hid : (longRatio b v - longRatio b u) * (slopeDen b u * slopeDen b v) =
      (2*(1-b))*(v-u) := by
    rw [longRatio,longRatio]
    field_simp
    unfold slopeDen
    ring
  constructor <;> rw [← mul_le_mul_iff_of_pos_right hp,hid]
  · linarith only [mul_le_mul_of_nonneg_right
      (show 10*(slopeDen b u*slopeDen b v) ≤ 2*(1-b) by linarith only [hhigh,h])
      (sub_nonneg.mpr he)]
  · linarith only [mul_le_mul_of_nonneg_right (show 2*(1-b) ≤ 2600*(slopeDen b u*slopeDen b v)
      by linarith only [hlow,hb]) (sub_nonneg.mpr he)]

theorem target_curve (hT : 0 < T) (hb : 0 < b) (h : b ≤ 1/1000)
    (hu : 157/100 ≤ u) (hu' : u ≤ 197/100) : Target b T (T*u) (T*longRatio b u) := by
  obtain ⟨h₁,h₂⟩ := den_range hb h hu hu'
  have hp : 0 < slopeDen b u := by linarith
  have hlo : u+107/100 ≤ longRatio b u := by
    have hr := (longRatio_growth hb h (le_refl (157/100)) hu' hu).1
    have hd := den_range hb h (le_refl (157/100)) (by norm_num)
    have hx : 265/100 ≤ longRatio b (157/100) :=
      (le_div_iff₀ (by linarith only [hd.1] : 0 < slopeDen b (157/100))).mpr
        (by linarith only [hd.2])
    linarith only [hr,hx,hu]
  have hhi : longRatio b u ≤ 70 := (div_le_iff₀ hp).mpr (by linarith)
  refine ⟨hT,hb,h,?_,?_,?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left hu hT.le]
  · linarith only [mul_le_mul_of_nonneg_left hu' hT.le]
  · linarith only [mul_le_mul_of_nonneg_left hlo hT.le]
  · linarith only [mul_le_mul_of_nonneg_left hhi hT.le]
  · have he : longRatio b u*slopeDen b u = 2*(u-1) := div_mul_cancel₀ _ hp.ne'
    unfold slopeDen at he
    linarith only [congrArg (fun z : ℝ => T^2*z) he]

namespace Target

variable {s a : Span} (h : Target b T d w)
include h

theorem perturbed
    (hd : |s.len-d| ≤ b*T/1000000) (hw : |a.len-w| ≤ b*T/1000000)
    (hc : |s.mid-a.mid| ≤ b*T/1000000) : Aligned s a T b := by
  have hb := h.bp
  have hT := h.tp
  have hbt := mul_pos hb hT
  have hsmall := mul_le_mul_of_nonneg_right h.small hT.le
  obtain ⟨hd₁,hd₂⟩ := abs_le.mp hd
  obtain ⟨hw₁,hw₂⟩ := abs_le.mp hw
  obtain ⟨hc₁,hc₂⟩ := abs_le.mp hc
  have hs₁ : 3*T/2 ≤ s.len := by linarith only [hd₁,hsmall,h.dmin,hT]
  have hs₂ : s.len ≤ 2*T := by linarith only [hd₂,hsmall,h.dmax,hT]
  have ha : 2*T ≤ a.len := by linarith only [hw₁,hsmall,h.wmin,h.dmin,hT]
  have he : 2*offset s a + s.len = a.len + 2*(s.mid-a.mid) := by
    unfold offset Span.mid Span.len
    ring
  have hoff : 53*T/100 ≤ offset s a := by
    linarith only [he,hc₁,h.wmin,hd₂,hw₁,hsmall,hT]
  have hhi : s.hi ≤ a.hi := by
    have he' : 2*(s.hi-a.hi) = s.len-a.len+2*(s.mid-a.mid) := by
      unfold Span.mid Span.len
      ring
    linarith only [he',hc₂,h.wmin,hd₂,hw₁,hsmall,hT]
  have hstart : 2*volume s a ≤ (1+b/1000)*(a.len*s.len) := by
    have h' : 2*offset s a + s.len ≤ (1+b/1000)*a.len := by
      linarith only [he,hc₂,mul_le_mul_of_nonneg_left ha hb.le,hbt]
    unfold volume
    linarith only [mul_le_mul_of_nonneg_right h' s.pos.le]
  have hsum : |(a.len-w) - (s.len-d) + 2*(s.mid-a.mid)| ≤ 4*(b*T/1000000) := by
    rw [abs_le]
    constructor <;> linarith only [hd₁,hd₂,hw₁,hw₂,hc₁,hc₂]
  have hprod : |a.len*s.len - w*d| ≤ 72*T*(b*T/1000000) := by
    rw [show a.len*s.len - w*d = (a.len-w)*s.len + w*(s.len-d) by ring]
    apply (abs_add_le _ _).trans
    have hw' : 0 ≤ w := by linarith only [h.wmin,h.dmin,hT]
    rw [abs_mul,abs_mul,abs_of_pos s.pos,abs_of_nonneg hw']
    linarith only [mul_le_mul hw hs₂ s.pos.le (by positivity),mul_le_mul h.wmax hd
      (abs_nonneg _) (by positivity)]
  have hdiff : |4*goodVol s a T - (1+b)*(a.len*s.len)| ≤ (b/1000)*(a.len*s.len) := by
    have hid : 4*goodVol s a T - (1+b)*(a.len*s.len) =
        2*T*((a.len-w) - (s.len-d) + 2*(s.mid-a.mid)) -
        (1+b)*(a.len*s.len - w*d) := by
      unfold goodVol
      linarith only [h.curve,congrArg (fun z : ℝ => 2*T*z) he]
    rw [hid]
    apply (abs_sub _ _).trans
    rw [abs_mul (2*T),abs_mul (1+b),abs_of_pos (by positivity : 0 < 2*T),abs_of_pos (by positivity : 0 < 1+b)]
    have h₁ := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 2*T by positivity)
    have h₂ := mul_le_mul (show 1+b ≤ 2 by linarith only [h.small]) hprod (abs_nonneg _)
      (by norm_num)
    have h₃ := mul_le_mul_of_nonneg_left (mul_le_mul ha hs₁ (by positivity) a.pos.le) hb.le
    linarith only [h₁,h₂,h₃,mul_pos hb (sq_pos_of_pos hT)]
  obtain ⟨h₁,h₂⟩ := abs_le.mp hdiff
  exact ⟨hT,hb,by linarith only [h.small],hoff,hhi,hs₁,hstart,
    by linarith only [h₁], by linarith only [h₂]⟩

theorem both
    (hd : |s.len-d| ≤ b*T/1000000) (hw : |a.len-w| ≤ b*T/1000000)
    (hc : |s.mid-a.mid| ≤ b*T/1000000) : Aligned s a T b ∧ Aligned s.rev a.rev T b := by
  refine ⟨h.perturbed hd hw hc,h.perturbed (by simpa only [Span.rev_len]) (by simpa only [Span.rev_len]) ?_⟩
  have he : s.rev.mid-a.rev.mid = -(s.mid-a.mid) := by
    simp only [Span.rev,Span.mid]
    ring
  rw [he,abs_neg]
  exact hc

end Target
end
end Sorting.Pooling.Pair
