module

public import Sorting.Pooling.COutput

@[expose] public section

/-!
# Finite area-coordinate quadrature for arbitrary requests
-/

namespace Sorting.Crown
open Tourney
open Finset

noncomputable section


open Tourney (TestFn step rootAt rootAt_nn rootAt_pow diffuse)
variable {n : ℕ} {N x y w a b : ℝ}

def scaled (N : ℝ) (x : ℝ) := N*x/2
def coordinate (N t : ℝ) := (2*t/N)^2

theorem occurs (hN : 0 < N) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    coordinate N y ≤ x^2 ↔ y ≤ scaled N x := by
  rw [coordinate,pow_le_pow_iff_left₀ (by positivity) hx (by decide),div_le_iff₀ hN,scaled]
  constructor <;> intro h <;> linarith only [h]

theorem portion (hn : 0 < n) (ha : 0 ≤ a) (hb : b ≤ 1) (he : a ≤ b)
    (hw : In01 w) :
    n*((b-a)*w) ≤
      (∑ i ∈ range n, if a ≤ step n i ∧ step n i < b then w else 0) + 1 := by
  let s := Ico ⌈a*n⌉₊ ⌈b*n⌉₊
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hi (i : ℕ) : i ∈ s ↔ a ≤ step n i ∧ step n i < b := by
    rw [mem_Ico,Nat.ceil_le,Nat.lt_ceil,step,le_div_iff₀ hp,div_lt_iff₀ hp]
  have hh : (range n).filter (fun i => a ≤ step n i ∧ step n i < b) = s := by
    ext i
    rw [mem_filter,←hi,and_iff_right_iff_imp]
    intro h
    exact mem_range.mpr ((mem_Ico.mp h).2.trans_le (Nat.ceil_le.mpr
      (mul_le_of_le_one_left hp.le hb)))
  have hc : (n:ℝ)*(b-a) ≤ (s.card:ℝ)+1 := by
    rw [show s.card = ⌈b*n⌉₊-⌈a*n⌉₊ from Nat.card_Ico _ _,Nat.cast_sub
      (Nat.ceil_mono (mul_le_mul_of_nonneg_right he hp.le))]
    linarith only [Nat.le_ceil (b*n),Nat.ceil_lt_add_one (mul_nonneg ha hp.le)]
  rw [←sum_filter,hh,sum_const,nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right hc hw.1,hw.2]

structure Slot (N p q : ℝ) : Prop where
  lo : 0 ≤ p
  ord : p ≤ q
  hi : q ≤ N/2

def seen (p q t : ℝ) := p ≤ t ∧ t < q
instance (p q t : ℝ) : Decidable (seen p q t) := by unfold seen;infer_instance

variable {p q : ℝ}

theorem Slot.bounds (h : Slot N p q) (hN : 0 < N) :
    coordinate N q ≤ 1 ∧ coordinate N p ≤ coordinate N q := by
  have hq := h.lo.trans h.ord
  have hu : 2*q/N ≤ 1 := (div_le_one hN).mpr (by linarith only [h.hi])
  have hl : 2*p/N ≤ 2*q/N := div_le_div_of_nonneg_right
    (by linarith only [h.ord]) hN.le
  have := h.lo
  exact ⟨pow_le_one₀ (by positivity) hu,pow_le_pow_left₀ (by positivity) hl _⟩

theorem Slot.sum (h : Slot N p q) (hN : 0 < N) (hn : 0 < n) (hw : In01 w) :
    n * ((coordinate N q - coordinate N p)*w) ≤
      (∑ i ∈ range n, if seen p q (scaled N (rootAt 1 n i)) then w else 0)+1 := by
  have hh := portion hn (sq_nonneg _) (h.bounds hN).1 (h.bounds hN).2 hw
  have he (i) : seen p q (scaled N (rootAt 1 n i)) ↔
      coordinate N p ≤ step n i ∧ step n i < coordinate N q := by
    have h₁ := occurs hN (rootAt_nn 1 n i) h.lo
    have h₂ := occurs hN (rootAt_nn 1 n i) (h.lo.trans h.ord)
    have h₃ : rootAt 1 n i ^ 2 = step n i := rootAt_pow 1 n i
    rw [h₃] at h₁ h₂
    rw [seen,←h₁,←not_le,←h₂,not_le]
  simp only [he]
  exact hh

end
end Sorting.Crown
