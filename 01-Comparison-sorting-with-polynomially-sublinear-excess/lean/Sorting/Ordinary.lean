module

public import Sorting.Bands
public import Sorting.EndpointPack
public import Sorting.Harvest

@[expose] public section

/-!
# Supplying the first two stages by directed tournaments
-/

namespace Sorting
noncomputable section
open Finset Tourney

def blur (M : ℕ) : ℝ := (1/(M:ℝ))/10

theorem blur_pos {M : ℕ} (hp : 0 < M) : 0 < blur M := by unfold blur;positivity

theorem blur_size {M : ℕ} (hp : 100 ≤ M) : blur M ≤ 1/1000 := by
  have hh : (100:ℝ) ≤ M := by exact_mod_cast hp
  have he := one_div_le_one_div_of_le (by norm_num) hh
  unfold blur
  linarith only [he]

theorem front_density {M n : ℕ} (hp : 0 < M) (hn : (M:ℝ) ≤ 210*n) :
    density true ≤ n*blur M := by
  change 1/2100 ≤ _
  rw [blur,div_div,← mul_div_assoc,mul_one,
    div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith only [hn]

theorem back_density {M n : ℕ} (hp : 0 < M) (hn : (M:ℝ) ≤ 15000*n) :
    density false ≤ n*blur M := by
  change 1/150000 ≤ _
  rw [blur,div_div,← mul_div_assoc,mul_one,div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith only [hn]

namespace Layout
variable {h : Layout} {a : Bool} {u : Finset Key} {x : Key} {y : Span}

theorem coarse_big (h : Layout) : 100 ≤ h.P := by unfold P;have := h.rp;omega

theorem front (h : Layout) (ha : h.Active u) (a : Bool) :
    ∃ t ⊆ u, Garden t (fun x => 2*h.V a x) (blur h.P) true := by
  obtain ⟨t,ht,hs,hn⟩ := h.front_group ha a
  refine ⟨t,ht,blur_pos h.pp,blur_size h.coarse_big,front_density h.pp hn,?_,?_⟩
  · intro x hx y hy he
    rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    rw [blur,div_div,mul_comm (h.P:ℝ) 10]
    linarith only [hs x hx y hy he]
  · intro x hx
    have hv := h.peak a (ha.1 (ht hx))
    change 2/5 ≤ _ ∧ _
    constructor <;> linarith only [hv.1,hv.2]

theorem entry_of_hit (hy : Hit u (fun x => 2*h.V a x) (blur h.P) 1 y) :
    ∃ x ∈ u, h.Entry a x y := by
  obtain ⟨he,x,hx,hv⟩ := hy
  refine ⟨x,hx,he,?_⟩
  rw [abs_le,blur] at hv
  rw [abs_le,w]
  have hp := one_div_pos.mpr (Nat.cast_pos.mpr h.pp : (0:ℝ) < h.P)
  constructor <;> linarith only [hv.1,hv.2,hp]

def backTarget (h : Layout) (a : Bool) (v : ℝ) (x : Key) := 2*(v-h.U a x)/v

theorem back (h : Layout) (ha : h.Active u) (a : Bool) :
    ∃ x ∈ u, ∃ t ⊆ u, ∀ v, |v-h.V a x| ≤ 2*h.w →
      Garden t (h.backTarget a v) (blur h.P) false ∧
      ∀ y : Span, y.hi = v →
        (∃ j ∈ t, |2*(v-y.lo)-v*h.backTarget a v j| ≤ 4*blur h.P*v) →
          ∃ j ∈ u, h.Whole a j y := by
  obtain ⟨x,hx,t,ht,hs,hn,hw⟩ := h.back_group ha a
  refine ⟨x,hx,t,ht,?_⟩
  intro v hv
  have hv' := abs_le.mp hv
  have hx' := h.peak a (ha.1 hx)
  have hl : 19/100 ≤ v := by linarith only [hv'.1,hx'.1,h.wlim]
  have hu : v ≤ 25/100 := by linarith only [hv'.2,hx'.2,h.wlim]
  have hp : 0 < v := by linarith only [hl]
  have hh (j) (hj : j ∈ t) : |v-h.V a j| ≤ 3*h.w := by
    have he : |h.V a j - h.V a x| ≤ h.w :=
      tile_close h.pp (le_trans (by norm_num) (h.peak a (ha.1 (ht hj))).1)
        (le_trans (by norm_num) hx'.1) (hw j hj)
    rw [abs_le] at he ⊢
    constructor <;> linarith only [he.1,he.2,hv'.1,hv'.2]
  refine ⟨⟨blur_pos h.pp,blur_size h.coarse_big,back_density h.pp hn,?_,?_⟩,?_⟩
  · intro i hi j hj he
    have ht' : h.backTarget a v i - h.backTarget a v j =
        2*(h.U a j-h.U a i)/v := by unfold backTarget;ring
    rw [ht',abs_div,abs_of_pos hp,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),le_div_iff₀ hp]
    have hh' := mul_le_mul_of_nonneg_left hu (blur_pos h.pp).le
    have heq : blur h.P = 4*(1/(40*h.P)) := by
      have := Nat.cast_pos (α := ℝ) |>.mpr h.pp
      unfold blur;field_simp;ring
    rw [heq] at hh' ⊢
    linarith only [hh',hs j hj i hi he.symm,abs_nonneg (h.U a j-h.U a i)]
  · intro j hj
    have ha' := ha.1 (ht hj)
    have h₁ := (abs_le.mp (hh j hj)).1
    rw [backTarget,le_div_iff₀ hp,div_le_iff₀ hp]
    change 1/40*v ≤ _ ∧ _
    constructor <;> linarith only [h₁,h.VU a j,(h.lengths a ha').1,h.wlim,hu,hl,
      (h.foot a ha').1]
  · rintro y hy ⟨j,hj,h₁⟩
    rw [backTarget,mul_div_cancel₀ _ hp.ne',abs_le] at h₁
    have he : blur h.P = h.w/10 := rfl
    rw [he] at h₁
    refine ⟨j,ht hj,by rw [hy];linarith only [hh j hj,h.wpos],?_⟩
    rw [abs_le]
    constructor <;> linarith only [h₁.1,h₁.2,mul_le_mul_of_nonneg_left hu h.wpos.le,h.wpos]

end Layout
end
end Sorting
