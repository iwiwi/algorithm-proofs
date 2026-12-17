module

public import Mathlib.Algebra.BigOperators.Field
public import Sorting.Bins

@[expose] public section

/-!
# Finite averages used in deterministic pricing arguments
-/

namespace Sorting
noncomputable section
open Finset

def In01 (x : ℝ) := 0 ≤ x ∧ x ≤ 1

theorem In01.mul {x y : ℝ} (hx : In01 x) (hy : In01 y) : In01 (x*y) :=
  ⟨mul_nonneg hx.1 hy.1,(mul_le_of_le_one_left hy.1 hx.2).trans hy.2⟩

namespace mean
variable {n m : ℕ} {F G : ℕ → ℝ} {a c ε : ℝ}

theorem congr (h : ∀ i < n, F i = G i) : mean n F = mean n G := by
  unfold mean
  rw [sum_congr rfl (fun i hi => h i (mem_range.mp hi))]

theorem mono (h : ∀ i < n, F i ≤ G i) : mean n F ≤ mean n G :=
  div_le_div_of_nonneg_right (sum_le_sum (fun i hi => h i (mem_range.mp hi))) (Nat.cast_nonneg _)

theorem const (hn : 0 < n) (a : ℝ) : mean n (fun _ => a) = a := by
  simp only [mean,sum_const,nsmul_eq_mul,card_range]
  exact mul_div_cancel_left₀ a (Nat.cast_pos.mpr hn).ne'

@[simp] theorem zero (n : ℕ) : mean n (fun _ => 0) = 0 := by simp [mean]

theorem nonneg (h : ∀ i < n, 0 ≤ F i) : 0 ≤ mean n F :=
  (zero n).symm.le.trans (mono h)
theorem le (hn : 0 < n) (h : ∀ i < n, F i ≤ a) : mean n F ≤ a :=
  (mono h).trans_eq (const hn _)
theorem lower (hn : 0 < n) (h : ∀ i < n, a ≤ F i) : a ≤ mean n F :=
  (const hn _).symm.le.trans (mono h)
theorem unit (hn : 0 < n) (h : ∀ i < n, In01 (F i)) : In01 (mean n F) :=
  ⟨nonneg fun i hi => (h i hi).1,le hn fun i hi => (h i hi).2⟩

theorem add (n : ℕ) (F G : ℕ → ℝ) :
    mean n (fun i => F i+G i) = mean n F + mean n G := by rw [mean,sum_add_distrib,add_div];rfl

theorem sub (n : ℕ) (F G : ℕ → ℝ) :
    mean n (fun i => F i-G i) = mean n F - mean n G := by rw [mean,sum_sub_distrib,sub_div];rfl

theorem mul (n : ℕ) (a : ℝ) (F : ℕ → ℝ) :
    mean n (fun i => a*F i) = a*mean n F := by
  rw [mean,← mul_sum,mean,mul_div_assoc]

theorem avg2 (n : ℕ) (F G : ℕ → ℝ) :
    mean n (fun i => (F i+G i)/2) = (mean n F + mean n G)/2 := by
  simp only [mean,← sum_div,sum_add_distrib]
  ring

theorem commute (n m : ℕ) (F : ℕ → ℕ → ℝ) :
    mean n (fun i => mean m (F i)) = mean m (fun j => mean n (fun i => F i j)) := by
  simp only [mean,← sum_div]
  rw [sum_comm,div_div,div_div]
  ring

theorem approx (hn : 0 < n) (h : ∀ i < n, F i ≤ G i + ε) :
    mean n F ≤ mean n G + ε := by
  simpa only [add,const hn] using
    mono (F := F) (G := fun i => G i + ε) h

theorem abs_sub_le (hn : 0 < n) (h : ∀ i < n, |F i - G i| ≤ ε) :
    |mean n F - mean n G| ≤ ε := by
  rw [abs_sub_le_iff]
  exact ⟨sub_le_iff_le_add'.mpr (approx hn fun i hi =>
    sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (h i hi)).1),
    sub_le_iff_le_add'.mpr (approx hn fun i hi =>
    sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (h i hi)).2)⟩

theorem subdivide (n m : ℕ) (F : ℕ → ℝ) :
    mean (n*m) F = mean n (fun i => mean m (fun j => F (i*m+j))) := by
  have h : ∑ i ∈ range (n*m), F i = ∑ i ∈ range n, ∑ j ∈ range m, F (i*m+j) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]
  simp only [mean,h,← sum_div,Nat.cast_mul,div_div,mul_comm (m:ℝ) (n:ℝ)]

theorem mass_bound (hn : 0 < n) (s : Finset ℕ) (hs : s ⊆ range n)
    (h : ∀ i < n, In01 (F i)) :
    (∑ i ∈ s, F i) ≤ (n:ℝ)*mean n F ∧ (n:ℝ)*mean n F ≤ (∑ i ∈ s, F i) + ((n:ℝ)-s.card) := by
  rw [mean,mul_div_cancel₀ _ (Nat.cast_pos.mpr hn).ne',← sum_sdiff hs]
  have hle : s.card ≤ n := by simpa using card_le_card hs
  have hh (i : ℕ) (hi : i ∈ range n \ s) := h i (mem_range.mp (mem_sdiff.mp hi).1)
  have h₁ := sum_nonneg (s := range n \ s) (fun i hi => (hh i hi).1)
  have h₂ := sum_le_sum (s := range n \ s) (fun i hi => (hh i hi).2)
  rw [sum_const,nsmul_eq_mul,mul_one,card_sdiff_of_subset hs,card_range,Nat.cast_sub hle] at h₂
  exact ⟨le_add_of_nonneg_left h₁,by linarith only [h₂]⟩

theorem split_bounds (hn : 0 < n)
    (h : ∀ i < n, In01 (F i)) (k : ℕ → ℕ) (hk : ∀ i < m, k i < n)
    (hi : Set.InjOn k ↑(range m)) :
    (∑ i ∈ range m, F (k i)) ≤ (n:ℝ)*mean n F ∧
    (n:ℝ)*mean n F ≤ (∑ i ∈ range m, F (k i)) + ((n:ℝ)-m) := by
  have hs : (range m).image k ⊆ range n := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (hk j (mem_range.mp hj))
  have hu := mass_bound hn _ hs h
  rw [card_image_iff.mpr hi,card_range,sum_image hi] at hu
  exact hu

theorem transfer (hn : 0 < n) (hm : m ≤ n)
    (h : ∀ i < n, In01 (F i)) (h' : ∀ i < n, In01 (G i))
    (k : ℕ → ℕ) (hk : ∀ i < m, k i < n)
    (hi : Set.InjOn k ↑(range m))
    (he : |(∑ i ∈ range m, F (k i)) - ∑ i ∈ range m, G i| ≤ ε) :
    |mean n F - mean n G| ≤ ((n:ℝ)-m+ε)/n := by
  obtain ⟨h₁,h₂⟩ := split_bounds hn h k hk hi
  have hs := mass_bound hn (range m) (range_mono hm) h'
  rw [card_range] at hs
  obtain ⟨h₃,h₄⟩ := abs_sub_le_iff.mp he
  rw [abs_sub_le_iff, le_div_iff₀ (Nat.cast_pos.mpr hn), le_div_iff₀ (Nat.cast_pos.mpr hn)]
  constructor <;> linarith only [h₁,h₂,hs.1,hs.2,h₃,h₄]

end mean
end
end Sorting
