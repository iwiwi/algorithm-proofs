module

public import Sorting.Pooling.CCarry

@[expose] public section

/-!
# Comparison to the fine reference at each winner
-/

namespace Sorting.Crown
open Tourney
open Finset

noncomputable section

variable {r s i j k n : ℕ} {L a e : ℝ} {F : ℝ → ℝ}

def aged (j r : ℕ) (F : ℝ → ℝ) := goodMean r (fun i => carry j r i 1 F)
def weight (d : ℕ) := 1 - 1/(size d:ℝ)

theorem loss_mono {i j : ℕ} (h : i ≤ j) : edgeLoss j ≤ edgeLoss i :=
  one_div_le_one_div_of_le (mul_pos huge_pos (Nat.cast_pos.mpr (size_pos _)))
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (size_mono h)) huge_pos.le)

theorem weight_succ (d : ℕ) : weight (d+1) = (weight d+1)/2 := by
  rw [weight,weight,size_succ,Nat.cast_mul,Nat.cast_ofNat,← div_div]
  ring

theorem weight_large (hd : 0 < k) : 1/2 ≤ weight k := by
  have he : (2:ℝ) ≤ size k := by
    simpa [size] using (Nat.cast_le (α := ℝ)).mpr (size_mono (show 1 ≤ k from hd))
  unfold weight
  linarith only [one_div_le_one_div_of_le (by norm_num) he]

theorem InOne : In01 1 := ⟨zero_le_one,le_rfl⟩

theorem aged_nonneg (h : TestFn F L) (j r : ℕ) : 0 ≤ aged j r F :=
  (goodMean.unit fun _ hi => carry_unit h hi InOne j).1

theorem base_lower (h : TestFn F L) (hf : Flat r F) (hr : 0 < r) (hn : 0 < n)
    (hd : bins r ∣ n) :
    diffuse n r F 1 / 4 ≤ aged 1 r F + edgeLoss r := by
  have he := local_replace h hf hr hn hd InOne 0
  have hh : aged 1 r F = (1/4:ℝ) * goodMean r (fun i => F (1 * inc r i 0)) := by
    unfold aged
    rw [← goodMean.mul]
    apply goodMean.congr
    intro i _
    rw [carry];ring
  rw [hh]
  linarith only [he,loss_pos r]

theorem aged_step (h : TestFn F L) (hf : Flat r F) (hr : 0 < r)
    (hn : 0 < n) (hd : bins r ∣ n) (hj : 0 < j) :
    (aged j r F + value j (diffuse n r F) 1)/2 - edgeLoss j - 2*edgeLoss r ≤
      aged (j+1) r F := by
  let V i := value j F (inc r i j)
  let A i := carry j r i 1 F
  have he : goodMean r (fun i => (A i + V i)/2) ≤ aged (j+1) r F + edgeLoss j := by
    apply goodMean.approx (loss_pos _).le
    intro i hi
    have ha := goodMean_lower (F := fun _ => A i) hj
      (fun _ _ => (carry_unit h hi InOne j).2)
    rw [mean.const (bins_pos j)] at ha
    unfold V value
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    rw [carry,goodMean.avg2,one_mul]
    unfold A at *
    linarith only [ha]
  rw [goodMean.avg2] at he
  have hh : value j (diffuse n r F) 1 ≤ goodMean r V + 3*edgeLoss r :=
    value_replace h hf hr hn hd j
  change (goodMean r A + _)/2 - _ - _ ≤ _
  linarith only [he,hh,loss_pos r]


end
end Sorting.Crown
