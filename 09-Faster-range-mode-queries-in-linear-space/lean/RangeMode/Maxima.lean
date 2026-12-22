module

public import RangeMode.Fringe
public import RangeMode.Directory

@[expose] public section

/-! Numeric optima on every interval, including empty and clipped spans. -/
namespace RangeMode.Fringe
open Positions

def freq (A : List Nat) (l r x : Nat) := (slice A l r).count x

def topKey (A : List Nat) (l r : Nat) :=
  key A (Directory.champion (fun i => freq A l r (key A i)) A.length)

def peak (A : List Nat) (l r : Nat) := freq A l r (topKey A l r)

theorem upper (A : List Nat) (l r x : Nat) : freq A l r x ≤ peak A l r := by
  by_cases hp : 0 < freq A l r x
  · have hx : x ∈ A := List.count_pos_iff.mp (Nat.lt_of_lt_of_le hp (slice_count_bound l r x))
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hx
    have hc := Directory.champion_spec (Nat.zero_lt_of_lt hi) (fun j => freq A l r (key A j))
    have hb := hc.2 i hi
    rwa [key_eq hi, he] at hb
  · omega

theorem freq_add (A : List Nat) (x : Nat) {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) :
    freq A a c x = freq A a b x + freq A b c x := by
  simp only [freq,← slice_append A hab hbc,List.count_append]

theorem empty_peak (A : List Nat) {l r : Nat} (h : r ≤ l) : peak A l r = 0 := by
  simp [peak,freq,slice,Nat.sub_eq_zero_of_le h]

theorem peak_mono (A : List Nat) (l : Nat) {r s : Nat} (h : r ≤ s) :
    peak A l r ≤ peak A l s := by
  by_cases hl : l ≤ r
  · let x := topKey A l r
    have hu := upper A l s x
    rw [freq_add A x hl h] at hu
    exact Nat.le_trans (Nat.le_add_right _ _) hu
  · rw [empty_peak A (by omega)]; omega

theorem positive_peak {A : List Nat} {l r : Nat} (hlr : l < r) (hr : r ≤ A.length) :
    0 < peak A l r := by
  have hl := slice_length (l := l) hr
  have he : slice A l r ≠ [] := by
    intro h
    rw [h,List.length_nil] at hl
    omega
  obtain ⟨x,hx,_⟩ := mode_exists _ he
  exact Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hx) (upper A l r x)

theorem crossing {A : List Nat} {l r k x : Nat} (hr : r ≤ A.length)
    (hl : l ≤ r) (h1 : (A.take l).count x < k) (h2 : k ≤ (A.take r).count x) :
    ∃ j, l ≤ j ∧ j < r ∧ key A j = x ∧
      (A.take j).count x + 1 = k ∧ (A.take (j+1)).count x = k := by
  have ht : Threshold.reach x k A ≤ r := (Threshold.reach_spec hr).mpr h2
  have hb : ¬ Threshold.reach x k A ≤ l := by
    rw [Threshold.reach_spec (Nat.le_trans hl hr)]
    omega
  let j := Threshold.reach x k A - 1
  have hj : l ≤ j ∧ j < r := by dsimp [j]; omega
  have he : Threshold.reach x k A = j+1 := by dsimp [j]; omega
  have hu : k ≤ (A.take (j+1)).count x :=
    (Threshold.reach_spec (by omega)).mp (Nat.le_of_eq he)
  have hd : ¬ k ≤ (A.take j).count x := by rw [← Threshold.reach_spec (by omega)]; omega
  have hs := step (A := A) (show j < A.length by omega) x
  exact ⟨j,hj.1,hj.2,by split at hs <;> omega,by split at hs <;> omega,by split at hs <;> omega⟩

theorem first_hit {A : List Nat} {l m r x : Nat} (hm : l ≤ m) (hmr : m ≤ r) (hr : r ≤ A.length)
    (hx : 0 < freq A l m x) :
    ∃ j, l ≤ j ∧ j < m ∧ key A j = x ∧ freq A j r x = freq A l r x := by
  have he := count_diff A x hm
  unfold freq at hx
  obtain ⟨j,hj,hjm,hk,hp,_⟩ := crossing (Nat.le_trans hmr hr) hm
    (x := x) (k := (A.take l).count x+1) (by omega) (by omega)
  have h1 := count_diff A x (Nat.le_trans hm hmr)
  have h2 := count_diff A x (show j ≤ r by omega)
  exact ⟨j,hj,hjm,hk,by unfold freq; omega⟩

theorem last_hit {A : List Nat} {l m r x : Nat} (hm : l ≤ m) (hmr : m ≤ r) (hr : r ≤ A.length)
    (hx : 0 < freq A m r x) :
    ∃ j, m ≤ j ∧ j < r ∧ key A j = x ∧ freq A l (j+1) x = freq A l r x := by
  have he := count_diff A x hmr
  unfold freq at hx
  obtain ⟨j,hj,hjr,hk,_,hp⟩ := crossing hr hmr (x := x) (k := (A.take r).count x)
    (by omega) (Nat.le_refl _)
  have h1 := count_diff A x (Nat.le_trans hm hmr)
  have h2 := count_diff A x (show l ≤ j+1 by omega)
  exact ⟨j,hj,hjr,hk,by unfold freq; omega⟩

theorem gain (A : List Nat) {l a b r : Nat} (hla : l ≤ a) (hab : a ≤ b) (hbr : b ≤ r)
    (hr : r ≤ A.length) :
    peak A l r ≤ peak A a b + (a-l) + (r-b) := by
  let x := topKey A l r
  have h1 : freq A l a x ≤ a-l := by
    rw [← slice_length (A := A) (l := l) (r := a) (by omega)]
    exact List.count_le_length
  have h2 : freq A b r x ≤ r-b := by
    rw [← slice_length (l := b) hr]
    exact List.count_le_length
  have h3 := upper A a b x
  change freq A l r x ≤ _
  rw [freq_add A x hla (by omega),freq_add A x hab hbr]
  omega

structure Opt (A : List Nat) (l r : Nat) (b : Best) : Prop where
  fits : Fits (freq A l r) b
  eq : b.freq = peak A l r

theorem Opt.exact {A : List Nat} {l r : Nat} {b : Best} (h : Opt A l r b)
    (hlr : l < r) (hr : r ≤ A.length) : Exact A l r b.key := by
  have hf : peak A l r ≤ (slice A l r).count b.key := h.eq ▸ h.fits
  exact ⟨hlr,hr,mode_of_positive (Nat.lt_of_lt_of_le (positive_peak hlr hr) hf)
    (fun x => Nat.le_trans (upper A l r x) hf)⟩

end RangeMode.Fringe
