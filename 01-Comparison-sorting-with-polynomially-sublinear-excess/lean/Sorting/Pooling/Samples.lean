module

public import Sorting.Pooling.Density

@[expose] public section

/-!
# A finite source of displacements covering nearly a full slot
-/

namespace Sorting.Pooling.Fold
open Finset

noncomputable section


open scoped Classical
variable {h : ℝ} {R K : ℕ} {n : Noise h}

structure FullNoise (R K : ℕ) {h : ℝ} (n : Noise h) : Prop where
  rp : 0 < (R:ℝ)
  kp : 0 < (K:ℝ)
  step : R*(K:ℝ)*width h ≤ 1/100000
  wp : 0 < width h
  many : 4799/10000 ≤ R*(n.points.card:ℝ)*width h
  radius : ∀ e ∈ n.points, |e| *(R:ℝ) ≤ 24/100

theorem ample (hr : 10^25 ≤ (R:ℝ)) (hk : 0 < (K:ℝ)) (hw : 0 < width h)
    (hs : R*(K:ℝ)*width h ≤ 1/100000) :
    ∃ n : Noise h, FullNoise R K n := by
  have hp : 0 < (R:ℝ) := by linarith only [hr]
  have hm : 1 ≤ (K:ℝ) := Nat.one_le_cast.mpr (Nat.cast_pos.mp hk)
  let a := (24/100)/((R:ℝ)*width h)
  let u := lattice (-a) a
  let f (j : ℤ) := (j:ℝ)*width h
  have ha : 0 < a := by unfold a;positivity
  have hn : (u.image f).Nonempty := ⟨f 0,mem_image_of_mem f
    (show (0:ℤ) ∈ lattice (-a) a from mem_lattice.mpr (by rw [Int.cast_zero];constructor <;> linarith))⟩
  have he (e) (he : e ∈ u.image f) : |e| *(R:ℝ) ≤ 24/100 := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp he
    have hj : |(j:ℝ)| ≤ a := abs_le.mpr (mem_lattice.mp hj)
    unfold f
    rw [abs_mul,abs_of_pos hw,mul_assoc,mul_comm (width h)]
    exact (le_div_iff₀ (by positivity)).mp hj
  let n : Noise h := ⟨u.image f,hn,fun _ he => by
      obtain ⟨j,_,rfl⟩ := mem_image.mp he
      exact ⟨j,rfl⟩,fun e hu => by
      apply (mul_le_mul_iff_of_pos_right hp).mp
      linarith only [he e hu,hr]⟩
  refine ⟨n,hp,hk,hs,hw,?_,he⟩
  have hf : Function.Injective f := fun _ _ h' =>
    Int.cast_injective (mul_right_cancel₀ hw.ne' h')
  have hh : (R:ℝ)*width h ≤ 1/100000 := by
    linarith only [hs,mul_le_mul_of_nonneg_left hm (mul_pos hp hw).le]
  have hc : a- -a-1 ≤ (n.points.card:ℝ) := by
    dsimp only [n]
    rw [card_image_of_injective _ hf]
    exact lattice_large _ _
  have ht : a*((R:ℝ)*width h) = 24/100 := div_mul_cancel₀ _ (mul_pos hp hw).ne'
  linarith only [mul_le_mul_of_nonneg_right hc (mul_pos hp hw).le,ht,hh]

theorem FullNoise.spaced (v : FullNoise R K n) : Spaced n.points id (width h) := by
  intro e he f hf hne
  obtain ⟨a,ha⟩ := n.aligned _ he
  obtain ⟨b,hb⟩ := n.aligned _ hf
  have hh : a ≠ b := fun h => hne (by rw [ha,hb,h])
  dsimp only [id]
  rw [ha,hb,←sub_mul,←Int.cast_sub,abs_mul,abs_of_pos v.wp]
  apply le_mul_of_one_le_left v.wp.le
  rw [← Int.cast_abs]
  exact_mod_cast (show 1 ≤ |a-b| by rw [le_abs];omega)

end
end Sorting.Pooling.Fold
