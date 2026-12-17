module

public import Sorting.Pooling.Matching
public import Sorting.Pooling.Bridge

@[expose] public section

/-!
# Receiving marks at three successive powers of two
-/

namespace Sorting.Pooling
noncomputable section

def theta := (40000:ℝ)⁻¹

structure Base (L B T : ℝ) : Prop where
  lp : 0 < L
  bp : 0 < B
  bs : B ≤ 1/1000
  lo : 1/(2:ℝ)^40 ≤ T
  hi : T < 1/(2:ℝ)^39
  atSize : ∃ k : ℕ, T*L = (1-Pair.margin B)*(2:ℝ)^(k+2)

variable {L B T b y : ℝ} {s t : Span}

theorem base_exists (hl : (2:ℝ)^50 ≤ L) (hb : 0 < B) (hs : B ≤ 1/1000) :
    ∃ T : ℝ, Base L B T := by
  have hp : 0 < L := (by norm_num : (0:ℝ) < 2^50).trans_le hl
  have hm : 0 < 1-Pair.margin B := by unfold Pair.margin;linarith only [hs]
  let x := L/((1-Pair.margin B)*2^42)
  let k := ⌈lg x⌉₊
  let T := (1-Pair.margin B)*2^(k+2)/L
  have hx : 1 ≤ x := (one_le_div (by positivity)).mpr (by
    linarith only [hl,Pair.margin_p hb])
  have hx' := zero_lt_one.trans_le hx
  have he : x ≤ (2:ℝ)^k := lg_ceil_pow hx'
  have hf : (2:ℝ)^k < x*2 := by
    apply lt_of_not_ge
    intro hh
    have hg := lg_mono (by positivity : 0 < x*2) hh
    rw [lg_mul hx' (by norm_num),lg_two_pow,show lg 2 = 1 by
      simpa using lg_two_pow 1] at hg
    exact (Nat.ceil_lt_add_one (lg_nonneg hx)).not_ge hg
  unfold x at he hf
  rw [div_le_iff₀ (by positivity)] at he
  rw [div_mul_eq_mul_div,lt_div_iff₀ (by positivity)] at hf
  refine ⟨T,hp,hb,hs,?_,?_,k,div_mul_cancel₀ _ hp.ne'⟩
  · unfold T
    rw [div_le_div_iff₀ (by positivity) hp,pow_add]
    linarith only [he]
  · unfold T
    rw [div_lt_div_iff₀ hp (by positivity),pow_add]
    linarith only [hf]

theorem Base.control (h : Base L B T) {j : ℕ} (hj : j ≤ 2) (he : y*2^j = T) :
    ∃ k, Pair.Control L B theta (y*L) k := by
  obtain ⟨k,hk⟩ := h.atSize
  have hp : (0:ℝ) < 2^j := by positivity
  have hy : 1/(2:ℝ)^42 ≤ y := by
    have hp' : 0 < y := pos_of_mul_pos_left (he.symm ▸
      ((by positivity : (0:ℝ) < 1/2^40).trans_le h.lo)) hp.le
    have hu := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj
    linarith only [mul_le_mul_of_nonneg_left hu hp'.le,he,h.lo]
  refine ⟨k+2-j,h.lp,h.bp,h.bs,by norm_num [theta],by norm_num [theta],?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right hy h.lp.le,h.lp]
  · apply (mul_right_cancel₀ hp.ne')
    rw [mul_assoc (1-Pair.margin B),← pow_add,Nat.sub_add_cancel (by omega : j ≤ k+2),
      mul_right_comm y L,he,hk]

namespace Pair
theorem Aligned.dilate (a : Aligned s t T b) (h : 0 < L) :
    Aligned (s.dilate h) (t.dilate h) (T*L) b := by
  have he : offset (s.dilate h) (t.dilate h) = offset s t*L := (sub_mul _ _ _).symm
  refine ⟨mul_pos a.tp h,a.bp,a.small,?_,mul_le_mul_of_nonneg_right a.high h.le,?_,?_,?_,?_⟩
  · rw [he];linarith only [mul_le_mul_of_nonneg_right a.gap h.le]
  · rw [Span.dilate_len];linarith only [mul_le_mul_of_nonneg_right a.wide h.le]
  · have hh := a.start
    unfold volume at hh ⊢
    rw [he,Span.dilate_len,Span.dilate_len]
    linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg L)]
  · have hh := a.low
    unfold goodVol at hh ⊢
    rw [he,Span.dilate_len,Span.dilate_len]
    linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg L)]
  · have hh := a.upper
    unfold goodVol at hh ⊢
    rw [he,Span.dilate_len,Span.dilate_len]
    linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg L)]

theorem edge (h : Base L B T) {j : ℕ} (hj : j ≤ 2) (he : y*2^j = T)
    (h₁ : Aligned s t y (tilt B)) (h₂ : Aligned s.rev t.rev y (tilt B)) :
    Good (s.dilate h.lp) (t.dilate h.lp) L B theta := by
  obtain ⟨k,hk⟩ := h.control hj he
  exact ⟨y*L,k,hk,h₁.dilate h.lp,by simpa only [Span.dilate_rev] using h₂.dilate h.lp⟩

end Pair
end
end Sorting.Pooling
