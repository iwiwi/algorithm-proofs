module

public import Sorting.Supply
public import Sorting.Footprint

@[expose] public section

/-!
# A large family of stages supplies a dense set of pivot requests
-/

namespace Sorting.Layout
noncomputable section
open Finset Jitter

variable {h : Layout} {a dir : Bool} {u : Finset Key} {x : Key} {g v q ν : ℝ}
  {K m d : ℕ} {s : Span}

theorem active_chart (ha : h.Active u) (a dir : Bool) :
    Chart u (h.W a dir) (h.W a (!dir)) h.L (boundK a) := by
  cases dir
  · exact (h.end_chart ha a).flip
  · exact h.end_chart ha a

theorem request_nn (ha : h.Active u) (hv : h.wants u a dir x v) : 0 ≤ v := by
  obtain ⟨j,hj,_,_,he⟩ := request_key hv
  by_contra! hn
  have hh : tile h.L v = 0 := Nat.floor_eq_zero.mpr
    (lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hn.le) zero_lt_one)
  have ht := tile_gt (h.W a dir j) h.L
  rw [he,hh,Nat.cast_zero] at ht
  have hL : (100:ℝ) ≤ h.L := by
    have he := h.res
    have hp := h.rp
    exact_mod_cast (show 100 ≤ h.L by omega)
  have hu := (h.ends a dir (ha.1 hj)).1
  linarith only [ht,mul_le_mul hL hu (by norm_num) (Nat.cast_nonneg _)]

theorem scaled_targets (ha : h.Active u) (a dir : Bool)
    (hg : 10^25 ≤ g) (hl : 1000*g^6 ≤ h.R) {p : Key → ℝ}
    (hp : ∀ x ∈ h.batch u a dir, |p x - h.W a dir x| ≤ 13*h.w) :
    ∃ t ⊆ h.batch u a dir, Lines.Dense h.R g t (fun x => h.R*p x) := by
  have h₁ : 0 < (h.R:ℝ) := Nat.cast_pos.mpr h.rp
  have h₂ : 0 < h.across dir := by cases dir;exact h.lp;exact h.pp
  have h₃ : h.across dir = h.L ∨ 10*h.across dir ≤ h.L := by
    cases dir;exact Or.inl rfl;exact Or.inr h.mesh_spacing
  have hr : h.R ≤ h.L := by have := h.res;omega
  apply (active_chart ha a dir).scatter h.groups_pos h₂ h₃
    (strip ha a dir _ (by cases dir;exact h.mesh_order;exact le_rfl)) hg hl hr
  · intro i hi
    rw [← mul_sub,abs_mul,abs_of_pos h₁]
    apply (mul_le_mul_of_nonneg_left (hp i hi) h₁.le).trans
    rw [w_eq,div_mul_eq_div_div,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ h₁]
    linarith only [h₁]
  · intro i hi
    obtain ⟨ha',hb'⟩ := h.ends a dir (ha.1 (in_batch hi))
    obtain ⟨hc,hd⟩ := abs_le.mp (hp i hi)
    have hlo : 1/10 ≤ p i := by linarith only [hc,ha',h.wlim]
    have hhi : p i ≤ 3/10 := by linarith only [hd,hb',h.wlim]
    constructor <;> linarith only [mul_le_mul_of_nonneg_left hlo h₁.le,
      mul_le_mul_of_nonneg_left hhi h₁.le]

theorem useful (ha : h.Active u) (hx : x ∈ h.batch u a dir)
    (hs : 1/3 ≤ (h.R:ℝ)*s.len) (ht : (h.R:ℝ)*s.len ≤ 1/2)
    (he : |s.mid - h.W a dir x| ≤ 14*h.w)
    (hk : 0 < K) (hp : 4*(h.L:ℝ) ≤ h.R*(K:ℝ)) (hq : 0 ≤ q) (hn : 2*ν ≤ q/5200) :
    2*ν ≤ q*mean K (wanted s K (h.wants u a dir x)) := by
  apply hn.trans
  rw [div_eq_mul_one_div q]
  apply mul_le_mul_of_nonneg_left _ hq
  apply requested h.rp h.res hk hp hs ht (mem_freq.mp hx).2
  intro j hj
  obtain ⟨hj',h₁,_⟩ := mem_patch.mp hj
  have hh := ends_nn a dir (ha.1 hj')
  refine ⟨hh,?_⟩
  have hv : |h.W a dir j - h.W a dir x| ≤ 6*h.w :=
    (tile_close h.groups_pos hh (ends_nn _ _ (ha.1 (in_batch hx))) h₁).trans h.groups_width
  apply (abs_sub_le _ (h.W a dir x) _).trans
  rw [abs_sub_comm (h.W a dir x)]
  apply (add_le_add hv he).trans
  have hr : 0 < (h.R:ℝ) := Nat.cast_pos.mpr h.rp
  rw [w_eq]
  field_simp
  norm_num

end
end Sorting.Layout
