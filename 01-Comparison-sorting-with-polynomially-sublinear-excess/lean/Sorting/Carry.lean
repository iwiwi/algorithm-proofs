module

public import Sorting.Approx

@[expose] public section

/-!
# Nominal rewards along all branches of a finite tournament

The state records a remaining depth, the rank chosen when the current
winner first entered the search, and its nominal upper scale.
-/

namespace Sorting.Tourney
noncomputable section

variable {r s i j k n : ℕ} {x y z L ε : ℝ} {F F' : ℝ → ℝ}

theorem goodMean.congr {A B : ℕ → ℝ} (h : ∀ i, Good r i → A i = B i) :
    goodMean r A = goodMean r B := by
  apply mean.congr
  intro i _
  split
  · apply h;assumption
  · rfl

theorem goodMean.mono {A B : ℕ → ℝ} (h : ∀ i, Good r i → A i ≤ B i) :
    goodMean r A ≤ goodMean r B := by
  simpa using goodMean.approx (show (0:ℝ) ≤ 0 from le_rfl) (G := A) (H := B)
    (fun i hi => by simpa using h i hi)

theorem goodMean.unit {A : ℕ → ℝ} (h : ∀ i, Good r i → In01 (A i)) :
    In01 (goodMean r A) := by
  apply mean.unit (bins_pos r)
  intro i _
  split
  · apply h;assumption
  · exact ⟨le_rfl,zero_le_one⟩

@[simp] theorem goodMean.zero (r : ℕ) : goodMean r (fun _ => 0) = 0 := by
  simp [goodMean]

theorem goodMean.mul (r : ℕ) (c : ℝ) (A : ℕ → ℝ) :
    goodMean r (fun i => c*A i) = c*goodMean r A := by
  simp only [goodMean,← mean.mul, mul_ite,mul_zero]

theorem goodMean.avg2 (r : ℕ) (A B : ℕ → ℝ) :
    goodMean r (fun i => (A i+B i)/2) = (goodMean r A + goodMean r B)/2 := by
  unfold goodMean
  rw [← mean.avg2]
  apply mean.congr
  intro i _
  split <;> simp

theorem goodMean.commute (r s : ℕ) (A : ℕ → ℕ → ℝ) :
    goodMean r (fun i => goodMean s (A i)) =
    goodMean s (fun j => goodMean r (fun i => A i j)) := by
  have h (r s : ℕ) (B : ℕ → ℕ → ℝ) :
      goodMean r (fun i => goodMean s (B i)) =
      mean (bins r) (fun i => mean (bins s) (fun j =>
        if Good r i ∧ Good s j then B i j else 0)) := by
    apply mean.congr
    intro i _
    by_cases he : Good r i <;> simp [he,goodMean]
  rw [h,h s r (fun j i => A i j),mean.commute (bins r) (bins s)
    (fun i j => if Good r i ∧ Good s j then A i j else 0)]
  simp only [and_comm]

def carry : ℕ → ℕ → ℕ → ℝ → (ℝ → ℝ) → ℝ
  | 0, _, _, _, _ => 0
  | 1, r, i, x, F => if r = 1 then F (x * inc r i 0)/4 else 0
  | j+2, r, i, x, F => goodMean (j+1) fun k =>
      (carry (j+1) r i x F + carry (j+1) (j+1) k (x * inc r i (j+1)) F)/2

def value (r : ℕ) (F : ℝ → ℝ) (x : ℝ) :=
  goodMean r (fun i => carry r r i x F)

theorem carry_unit (h : TestFn F L) (hi : Good r i) (hx : In01 x) (j : ℕ) :
    In01 (carry j r i x F) := by
  induction j generalizing r i x with
  | zero => exact ⟨le_rfl,zero_le_one⟩
  | succ j ih =>
    have hu := hx.mul ((inc_mem r i j).unit hi.lt)
    rcases j with _|j
    · rw [carry]
      split
      · have he := h.unit _ hu
        exact ⟨by linarith only [he.1],by linarith only [he.2]⟩
      · exact ⟨le_rfl,zero_le_one⟩
    · rw [carry]
      apply goodMean.unit
      intro k hk
      have he := ih hi hx
      have he' := ih hk hu
      exact ⟨by linarith only [he.1,he'.1],by linarith only [he.2,he'.2]⟩

theorem value_unit (h : TestFn F L) (hx : In01 x) (r : ℕ) :
    In01 (value r F x) :=
  goodMean.unit fun _ hi => carry_unit h hi hx _

theorem carry_transfer (he : 0 ≤ ε) {t : ℕ → ℝ}
    (h : ∀ z, In01 z → F z ≤ goodMean s (fun k => F' (z * t k)) + ε)
    (hi : Good r i) (hx : In01 x) (j : ℕ) :
    carry j r i x F ≤ goodMean s (fun k => carry j r i (x*t k) F') + ε := by
  induction j generalizing r i x with
  | zero => simp [carry,he]
  | succ j ih =>
    have hu := hx.mul ((inc_mem r i j).unit hi.lt)
    rcases j with _|j
    · by_cases hr : r = 1
      · have hh := h _ hu
        simp only [carry,ite_eq_left hr]
        have hrew : (fun k => F' (x*t k*inc r i 0)/4) =
            fun k => (1/4:ℝ)*F' (x*inc r i 0*t k) := by
          funext k
          rw [mul_right_comm x];ring
        rw [hrew,goodMean.mul]
        linarith only [hh,he]
      · simp [carry,hr,he]
    · simp only [carry]
      rw [goodMean.commute s (j+1) (fun k q =>
        (carry (j+1) r i (x*t k) F' +
          carry (j+1) (j+1) q (x*t k * inc r i (j+1)) F')/2)]
      apply goodMean.approx he
      intro q hq
      rw [goodMean.avg2]
      have he' := ih hq hu
      simp_rw [mul_right_comm x (t _) (inc r i (j+1))]
      linarith only [ih hi hx,he']

theorem value_transfer (he : 0 ≤ ε) {t : ℕ → ℝ}
    (h : ∀ z, In01 z → F z ≤ goodMean s (fun k => F' (z * t k)) + ε)
    (r : ℕ) : value r F 1 ≤ goodMean s (fun k => value r F' (t k)) + ε := by
  unfold value
  rw [goodMean.commute s r (fun k i => carry r r i (t k) F')]
  apply goodMean.approx he
  intro i hi
  simpa only [one_mul] using carry_transfer he h hi (show In01 1 from ⟨zero_le_one,le_rfl⟩) r

theorem value_replace (h : TestFn F L) (hf : Flat r F) (hr : 0 < r)
    (hn : 0 < n) (hd : bins r ∣ n) (j : ℕ) :
    value j (diffuse n r F) 1 ≤ goodMean r (fun i => value j F (inc r i j)) + 3*edgeLoss r :=
  value_transfer (by have := loss_pos r;positivity) (t := fun i => inc r i j)
    (fun _ hz => local_replace h hf hr hn hd hz j) j

end
end Sorting.Tourney
