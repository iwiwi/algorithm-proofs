module

public import Sorting.Pooling.CRanks

@[expose] public section

/-!
# Controlling the discretization after one smoothed rank
-/

namespace Sorting.Crown
open Tourney
open Finset

noncomputable section

def Cell (r i : ℕ) (x : ℝ) :=
  rootAt r (bins r) i ≤ x ∧ x ≤ rootAt r (bins r) (i+1)

def inc (r i j : ℕ) := rad j
  ((rootAt r (bins r) i ^ size j + rootAt r (bins r) (i+1) ^ size j)/2)

def Flat (r : ℕ) (F : ℝ → ℝ) := ∀ i, Good r i → ∀ x y, Cell r i x → Cell r i y →
  x ≤ y → ∀ z, In01 z → |F (z*x) - F (z*y)| ≤ edgeLoss r

variable {r s i j k n m : ℕ} {x y z L : ℝ} {F : ℝ → ℝ}

theorem Cell.unit (hx : Cell r i x) (hi : i < bins r) : In01 x :=
  ⟨(rootAt_nn _ _ _).trans hx.1,hx.2.trans (rootAt_mem r (bins_pos r) hi).2⟩

theorem inc_mem (r i j : ℕ) : Cell r i (inc r i j) := by
  have ha := rootAt_nn r (bins r) i
  have hb := rootAt_nn r (bins r) (i+1)
  have he := pow_le_pow_left₀ ha (rootAt_mono r (bins r) (Nat.le_succ i)) (size j)
  constructor
  · apply (rad_pow j ha).symm.le.trans (rad_mono _ (pow_nonneg ha _) _)
    linarith only [he]
  · apply le_trans _ (rad_pow j hb).le
    apply rad_mono _ (by positivity)
    linarith only [he]

theorem Flat.close (h : Flat r F) (hi : Good r i) (hx : Cell r i x) (hy : Cell r i y)
    (hz : In01 z) : |F (z*x) - F (z*y)| ≤ edgeLoss r := by
  rcases le_total x y with he|he
  · exact h _ hi _ _ hx hy he _ hz
  · rw [abs_sub_comm];exact h _ hi _ _ hy hx he _ hz

theorem flat_top (h : TestFn F L) (hc : L/(margin r:ℝ) ≤ edgeLoss r) : Flat r F := by
  intro i hi x y hx hy hxy z hz
  obtain ⟨hp,he⟩ := hi.ratio hx.1 hxy hy.2
  have hu := hy.unit hi.lt
  apply (h.lip _ _ (hz.mul (hx.unit hi.lt)) (hz.mul hu)).trans
  rw [abs_of_nonpos (sub_nonpos.mpr (mul_le_mul_of_nonneg_left hxy hz.1)),neg_sub,← mul_sub]
  apply le_trans _ hc
  rw [div_eq_mul_one_div L]
  apply mul_le_mul_of_nonneg_left _ h.nn
  apply (mul_le_of_le_one_left (sub_nonneg.mpr hxy) hz.2).trans
  have hd := mul_le_of_le_one_right (sub_nonneg.mpr ((div_le_one hp).mpr hxy)) hu.2
  rw [sub_mul,one_mul,div_mul_cancel₀ _ hp.ne'] at hd
  exact hd.trans he

theorem flat_next (h : TestFn F L) (hn : 0 < n) (hs : s ≤ 2*r+20)
    (hc : (L+1)/n ≤ edgeLoss r/2) : Flat r (diffuse n s F) := by
  intro i hi x y hx hy hxy z hz
  obtain ⟨hp,he⟩ := hi.ratio hx.1 hxy hy.2
  have hp' : 0 < x := (rad_p r (div_pos (Nat.cast_pos.mpr hi.pos) (bins_rpos r))).trans_le hx.1
  have hv : In01 (x/y) := ⟨(div_pos hp' hp).le,(div_le_one hp).mpr hxy⟩
  have ha : (z*x)^size s = (z*y)^size s*(x/y)^size s := by
    rw [← mul_pow,mul_assoc,mul_div_cancel₀ _ hp.ne']
  apply (smooth_scaled h hn (hz.mul (hx.unit hi.lt)) (hz.mul (hy.unit hi.lt))
    (pow_pos (div_pos hp' hp) _) (pow_le_one₀ hv.1 hv.2) ha).trans
  have hg := (pow_gap hv.1 hv.2 (size s)).2
  rw [one_pow,one_mul,mul_one] at hg
  have hm := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) (size s))
  rw [← mul_div_assoc,mul_one] at hm
  have ht := div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr (size_mono hs))
    (margin_rpos r).le
  linarith only [hg,hm,ht,smooth_budget r,hc]

theorem fine_mem (hm : 0 < m) (hk : k < m) : Cell r i (rootAt r (bins r*m) (i*m+k)) := by
  have h (a : ℕ) : rootAt r (bins r*m) (a*m) = rootAt r (bins r) a := by
    unfold rootAt step
    rw [Nat.cast_mul,Nat.cast_mul,mul_div_mul_right _ _ (Nat.cast_pos.mpr hm).ne']
  constructor
  · rw [← h]; exact rootAt_mono _ _ (Nat.le_add_right _ _)
  · rw [← h]; apply rootAt_mono
    rw [Nat.succ_mul];omega

theorem goodMean.approx {G H : ℕ → ℝ} {ε : ℝ} (hp : 0 ≤ ε)
    (h : ∀ i, Good r i → G i ≤ H i + ε) :
    goodMean r G ≤ goodMean r H + ε := by
  apply mean.approx (bins_pos r)
  intro i _
  by_cases he : Good r i
  · simpa only [ite_eq_left he] using h i he
  · simp [he,hp]

theorem local_replace (h : TestFn F L) (hf : Flat r F) (hr : 0 < r)
    (hn : 0 < n) (hd : bins r ∣ n) (hz : In01 z) (j : ℕ) :
    diffuse n r F z ≤ goodMean r (fun i => F (z * inc r i j)) + 3*edgeLoss r := by
  obtain ⟨m,rfl⟩ := hd
  have hm := Nat.pos_of_mul_pos_left hn
  let G (i : ℕ) := mean m (fun k => F (z * rootAt r (bins r*m) (i*m+k)))
  have hu : ∀ i < bins r, G i ≤ 1 := by
    intro i hi
    exact mean.le hm fun k hk =>
      (h.unit _ (hz.mul ((fine_mem hm hk).unit hi))).2
  have he : goodMean r G ≤ goodMean r (fun i => F (z*inc r i j)) + edgeLoss r := by
    apply goodMean.approx (loss_pos _).le
    intro i hi
    apply mean.le hm
    intro k hk
    exact sub_le_iff_le_add'.mp
      (abs_sub_le_iff.mp (hf.close hi (fine_mem hm hk) (inc_mem _ _ _) hz)).1
  rw [diffuse,mean.subdivide]
  apply (goodMean_lower hr hu).trans
  linarith only [he]

end
end Sorting.Crown
