module

public import Sorting.Pooling.Strips

@[expose] public section

/-!
# Lower mass for either length in each strip of the curve
-/

namespace Sorting.Pooling.Fold
open Finset

noncomputable section


open Sorting.Pooling.Pair (slopeDen longRatio)
variable {Z b h δ u v : ℝ} {p : Pt δ}

theorem weight_mono {r l : ℝ} (hp : 0 < Z) (hl : 0 < l) (he : l ≤ r) (s : Bool) :
    weight s Z r ≤ weight s Z l := by
  unfold weight
  split
  · exact one_div_le_one_div_of_le hl he
  exact div_le_div_of_nonneg_left hp.le (by positivity)
    (mul_le_mul (add_le_add he le_rfl) (add_le_add he le_rfl) (by positivity)
      (by have := hl.trans_le he;positivity))

theorem ratio_identity (hz : 0 < Z) (hu : 0 < slopeDen b u)
    (hv : 0 < slopeDen b v) (hp : 1 < v) :
    (strip Z b false v - strip Z b false u) * weight false Z (strip Z b false v) *
      v * slopeDen b u * (1-b*v) = (v-u)*slopeDen b v := by
  have hl : 0 < v-1 := sub_pos.mpr hp
  simp only [strip,weight,ratio,Bool.false_eq_true,ite_false,longRatio]
  field_simp
  unfold slopeDen
  ring

namespace Curve
variable (t : Curve Z b h δ)
include t

theorem strip_lb (hu : 157/100 ≤ u) (hv : v ≤ 197/100) (he : u ≤ v) (he' : v-u ≤ δ)
    (s : Bool) :
    999/1000*((v-u)/v) ≤
      (strip Z b s v-strip Z b s u)*weight s Z (strip Z b s v) := by
  have hp : 0 < v := by linarith only [he,hu]
  have hz := t.scale.pos
  cases s
  · have hx := Pair.den_range t.bp t.bs hu (he.trans hv)
    have hy := Pair.den_range t.bp t.bs (hu.trans he) hv
    have hx' : 0 < slopeDen b u := by linarith only [hx.1]
    have hy' : 0 < slopeDen b v := by linarith only [hy.1]
    have hb : 0 < 1-b*v := by
      linarith only [mul_le_mul t.bs hv hp.le (by norm_num)]
    have hd : 999/1000*slopeDen b u ≤ slopeDen b v := by
      have ha : slopeDen b u - slopeDen b v = (1+b)*(v-u) := by unfold slopeDen;ring
      have hq := mul_le_mul (show 1+b ≤ 2 by linarith only [t.bs])
        (he'.trans t.ds) (sub_nonneg.mpr he) (by norm_num)
      linarith only [ha,hq,hx.1]
    rw [←mul_div_assoc,div_le_iff₀ hp,← mul_le_mul_iff_of_pos_right hx',
      ← mul_le_mul_iff_of_pos_right hb,ratio_identity hz hx' hy' (by linarith only [hu,he])]
    have hn := mul_nonneg (mul_nonneg (sub_nonneg.mpr he) hx'.le) (mul_nonneg t.bp.le hp.le)
    linarith only [hn,mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr he)]
  · simp only [strip,ratio,weight,ite_true]
    field_simp
    linarith

theorem strip_sum (hp : p ∈ domain δ) (s : Bool) :
    99/100*(δ/(arg p+δ)) ≤
      ∑ l ∈ lengths Z b h s p, width h * weight s Z l.x := by
  let u := arg p
  let v := u+δ
  let A := strip Z b s u
  let D := strip Z b s v
  have hd := t.domain_bounds hp
  have hs : u ≤ v := le_add_of_nonneg_right t.dp.le
  have he : v-u = δ := add_sub_cancel_left _ _
  have hb : A ≤ D := t.monotone hd.1 hd.2 hs s
  have h₁ : 0 < A := (t.ends hd.1 (hs.trans hd.2) s).pos t.scale
  have h₂ : D ≤ 1 := ((t.ends (hd.1.trans hs) hd.2 s).range t.scale).2.trans (by norm_num)
  have hf := (Pt.amount t.wp h₁.le hb h₂).1
  have hz : 0 < v := by unfold v u;linarith only [hd.1,t.dp]
  have hg : 999/1000*(D-A) ≤ (lengths Z b h s p).card*width h := by
    have hm : Z*δ ≤ D-A := he ▸ (t.change hd.1 hd.2 hs s).1
    exact le_trans (by linarith only [t.grain,hm,t.wp]) hf
  have hu := t.strip_lb hd.1 hd.2 hs he.le s
  rw [he] at hu
  have hy := weight_pos t.scale.pos (h₁.trans_le hb) s
  have hw := mul_le_mul_of_nonneg_right hg hy.le
  have hr := div_pos t.dp hz
  apply le_trans _ (size_le_sum (c := width h*weight s Z D) (fun l hl =>
    mul_le_mul_of_nonneg_left
      (weight_mono t.scale.pos ((t.positions hp hl).1.pos t.scale)
        (show l.x ≤ D from (Pt.in_segment.mp hl).2.le) s) t.wp.le))
  change 99/100*(δ/v) ≤ _
  change 999/1000*(δ/v) ≤ (D-A)*weight s Z D at hu
  linarith only [hu,hw,hr]

end Curve

end
end Sorting.Pooling.Fold
