module

public import Sorting.Mean

@[expose] public section

/-!
# Elementary counting estimates for finite populations
-/

namespace Sorting
noncomputable section
open Finset

variable {α β : Type} {s : Finset α} {t : Finset β} {x y d c : ℝ}

theorem sum_le_size {f : α → ℝ} (h : ∀ i ∈ s, f i ≤ c) :
    ∑ i ∈ s, f i ≤ (s.card:ℝ)*c := by
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum h

theorem size_le_sum {f : α → ℝ} (h : ∀ i ∈ s, c ≤ f i) :
    (s.card:ℝ)*c ≤ ∑ i ∈ s, f i := by
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum h

theorem card_cover [DecidableEq α] {w : β → Finset α}
    (h : ∀ i ∈ s, ∃ j ∈ t, i ∈ w j)
    (hc : ∀ j ∈ t, ((w j).card:ℝ) ≤ c) : (s.card:ℝ) ≤ (t.card:ℝ)*c := by
  have hs : s ⊆ t.biUnion w := fun i hi => mem_biUnion.mpr (h i hi)
  have he := Nat.cast_le (α := ℝ) |>.mpr ((card_le_card hs).trans card_biUnion_le)
  rw [Nat.cast_sum] at he
  exact he.trans (sum_le_size hc)

theorem count_fibers [DecidableEq β] {f : α → β}
    (h : ∀ i ∈ s, f i ∈ t)
    (hc : ∀ j ∈ t, ((s.filter fun i => f i = j).card:ℝ) ≤ c) :
    (s.card:ℝ) ≤ (t.card:ℝ)*c := by
  rw [card_eq_sum_card_fiberwise (f := f) (t := t) h,Nat.cast_sum]
  exact sum_le_size hc

def lattice (x y : ℝ) := Icc ⌈x⌉ ⌊y⌋

theorem mem_lattice {k : ℤ} : k ∈ lattice x y ↔ x ≤ (k:ℝ) ∧ (k:ℝ) ≤ y := by
  rw [lattice,mem_Icc,Int.ceil_le,Int.le_floor]

theorem lattice_size (h : x ≤ y) : ((lattice x y).card:ℝ) ≤ y-x+1 := by
  rw [lattice,Int.card_Icc]
  by_cases he : 0 ≤ ⌊y⌋+1-⌈x⌉
  · rw [← Int.cast_natCast,Int.toNat_of_nonneg he,Int.cast_sub,Int.cast_add,Int.cast_one]
    linarith only [Int.floor_le y,Int.le_ceil x]
  · rw [Int.toNat_of_nonpos (by omega),Nat.cast_zero];linarith only [h]

theorem lattice_large (x y : ℝ) : y-x-1 ≤ ((lattice x y).card:ℝ) := by
  rw [lattice,Int.card_Icc,← Int.cast_natCast]
  have he := Int.cast_le (R := ℝ) |>.mpr (Int.self_le_toNat (⌊y⌋+1-⌈x⌉))
  rw [Int.cast_sub,Int.cast_add,Int.cast_one] at he
  linarith only [he,Int.lt_floor_add_one y,Int.ceil_lt_add_one x]

theorem count_naturals {u : Finset ℕ} (h : x ≤ y)
    (hc : ∀ i ∈ u, x ≤ (i:ℝ) ∧ (i:ℝ) ≤ y) : (u.card:ℝ) ≤ y-x+1 := by
  have hs : u.card ≤ (lattice x y).card := by
    apply card_le_card_of_injOn (fun i : ℕ => (i:ℤ))
    · intro i hi
      change (i:ℤ) ∈ lattice x y
      rw [mem_lattice,Int.cast_natCast]
      exact hc i hi
    · exact Int.ofNat_injective.injOn
  exact (Nat.cast_le.mpr hs).trans (lattice_size h)

def Spaced (s : Finset α) (f : α → ℝ) (d : ℝ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → d ≤ |f i - f j|

theorem Spaced.sub {f : α → ℝ} {v : Finset α} (h : Spaced s f d) (hs : v ⊆ s) :
    Spaced v f d := fun i hi j hj => h i (hs hi) j (hs hj)

theorem floor_dist {u v : ℝ} (h : ⌊u⌋ = ⌊v⌋) : |u-v| < 1 := by
  rw [abs_lt]
  constructor <;> linarith only [Int.floor_le v,Int.floor_le u,Int.lt_floor_add_one u,
    Int.lt_floor_add_one v,congrArg (fun z : ℤ => (z:ℝ)) h]

theorem Spaced.pack {f : α → ℝ} (h : Spaced s f d) (hd : 0 < d) (he : x ≤ y)
    (hc : ∀ i ∈ s, x ≤ f i ∧ f i ≤ y) : (s.card:ℝ) ≤ (y-x)/d+2 := by
  have hs : s.card ≤ (lattice (x/d-1) (y/d)).card := by
    apply card_le_card_of_injOn (fun i => ⌊f i/d⌋)
    · intro i hi
      change ⌊f i/d⌋ ∈ lattice (x/d-1) (y/d)
      rw [mem_lattice]
      have hh := hc i hi
      exact ⟨by linarith only [Int.lt_floor_add_one (f i/d),
        div_le_div_of_nonneg_right hh.1 hd.le],
        (Int.floor_le _).trans (div_le_div_of_nonneg_right hh.2 hd.le)⟩
    · intro i hi j hj hv
      by_contra hn
      have hh := floor_dist hv
      rw [← sub_div,abs_div,abs_of_pos hd,div_lt_iff₀ hd,one_mul] at hh
      exact not_le_of_gt hh (h i hi j hj hn)
  have hh := lattice_size (show x/d-1 ≤ y/d by
    linarith only [div_le_div_of_nonneg_right he hd.le])
  apply (Nat.cast_le.mpr hs).trans
  rw [sub_div]
  linarith only [hh]

end
end Sorting
