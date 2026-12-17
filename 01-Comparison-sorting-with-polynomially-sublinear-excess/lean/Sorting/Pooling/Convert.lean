module

public import Sorting.Pooling.Marked

@[expose] public section

/-!
# Turning delivered tags into disjoint comparison savings
-/

namespace Sorting.Pooling
open Finset

noncomputable section


open scoped Classical

variable {A D I : Type} [Fintype A] [Fintype D] {x : A → ℝ} {y : D → ℝ}
  {k : A → D → ℝ} {r : ℝ}

omit [Fintype D] in
theorem tally_move (f : I → A) (u : Finset I) (k : A → D → ℝ) (d : D) :
    move (tally f u) k d = ∑ i ∈ u, k (f i) d := by
  rw [←tally_value f u (fun a => k a d),value,move]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem loss_under (hk : Kernel k) (h : y ≤ move x k) (hr : 0 ≤ r) (z : A → ℝ) :
    loss (r • y - move z k) ≤ loss (r • x-z) := by
  have he : r • y ≤ move (r • x) k := by
    rw [move_smul]
    exact fun i => mul_le_mul_of_nonneg_left (h i) hr
  exact (loss_mono (sub_le_sub he le_rfl)).trans (hk.contract _ _)

omit [Fintype D] in
theorem Capped.scale (hx : Capped x r) {t : ℝ} (ht : 0 ≤ t) :
    Capped (t • x) (t*r) := by
  refine ⟨fun i => mul_nonneg ht (hx.1 i),?_⟩
  simp only [Pi.smul_apply,smul_eq_mul,←mul_sum]
  exact mul_le_mul_of_nonneg_left hx.2 ht

omit [Fintype D] in
theorem overlap_scale (x : Bool × A → ℝ) (hr : 0 ≤ r) :
    Pair.overlap (r • x) = r*Pair.overlap x := by
  simp only [Pair.overlap,Pi.smul_apply,smul_eq_mul,mul_sum,mul_min_of_nonneg _ _ hr]

namespace Fold.Curve

variable {Z h b δ : ℝ} (t : Curve Z b h δ)

def presentSet (f : I → Label h 6) (u : Finset I) (Z b δ : ℝ) :=
  u.filter (fun i => Present Z b δ (f i))

theorem collect_tally (f : I → Label h 6) (u : Finset I) :
    move (tally f u) t.collect = tally (t.assign ∘ f) (presentSet f u Z b δ) := by
  ext a
  rw [tally_move,tally,part,presentSet,filter_filter]
  unfold collect
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  congr 2
  ext i
  simp

theorem final_loss (f : I → Label h 6) (u : Finset I) (hr : 0 ≤ r) :
    loss (r • demand h δ - tally (t.assign ∘ f) (presentSet f u Z b δ)) ≤
      loss (r • quotaAt Z 6 - tally f u) := by
  rw [←collect_tally]
  exact loss_under t.collect_kernel t.covers hr _

end Fold.Curve

namespace Fold.Pairing

variable {L B T h δ γ ρ : ℝ} [Fintype I] [DecidableEq I]

theorem paid (t : Pairing L B T h δ ρ) {z : I → Span} {d : ℕ} {f : I → Label h 6} {u : Finset I}
    (hu : ∀ i ∈ u, Fits γ ρ (f i) (z i))
    (hc : change B z d + Pair.reward B * loss ((Fintype.card I:ℝ) • quotaAt (64*T) 6 - tally f u) ≤
      (158/100000)*B*Fintype.card I) : Paid t.src z d := by
  apply paid_of_delivery t.src (v := Curve.presentSet f u (64*T) (Pair.tilt B) δ)
    (f := t.toCurve.assign ∘ f) (q := (Fintype.card I:ℝ) • demand h δ)
  · intro a i hi j hj he hf
    obtain ⟨hi,hp⟩ := mem_filter.mp hi
    obtain ⟨hj,hq⟩ := mem_filter.mp hj
    exact t.good hp hq he hf (hu i hi) (hu j hj)
  · rw [overlap_scale _ (Nat.cast_nonneg _),mul_comm]
    exact mul_le_mul_of_nonneg_left t.toCurve.matched (Nat.cast_nonneg _)
  · have he := t.toCurve.final_loss f u (Nat.cast_nonneg (α := ℝ) (Fintype.card I))
    have hr : 0 ≤ Pair.reward B := by unfold Pair.reward;have := t.src.bp;positivity
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left he hr)).trans hc

end Fold.Pairing

end
end Sorting.Pooling
