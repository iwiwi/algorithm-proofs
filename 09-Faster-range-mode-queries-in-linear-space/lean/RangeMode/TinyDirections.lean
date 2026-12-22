module

public import RangeMode.CrossQuery
public import RangeMode.RiseImage

@[expose] public section

namespace RangeMode.Tiny
open Probe Packed Thin Digits Deep Fringe

theorem quick (A : List Nat) (l r x : Nat) : freq A l r x ≤ r-l := by
  apply Nat.le_trans List.count_le_length
  unfold slice
  rw [List.length_take]; exact Nat.min_le_left _ _

theorem right_lip (A : List Nat) (l : Nat) {r s : Nat} (hrs : r ≤ s) :
    peak A l s ≤ peak A l r + (s-r) := by
  let x := topKey A l s
  change freq A l s x ≤ _
  by_cases he : l ≤ r
  · rw [freq_add A x he hrs]
    exact Nat.add_le_add (upper A l r x) (quick A r s x)
  · have := quick A l s x; omega

theorem left_lip (A : List Nat) (s : Nat) {l r : Nat} (hlr : l ≤ r) :
    peak A l s ≤ peak A r s + (r-l) := by
  let x := topKey A l s
  change freq A l s x ≤ _
  by_cases he : r ≤ s
  · rw [freq_add A x hlr he,Nat.add_comm]
    exact Nat.add_le_add (upper A r s x) (quick A l r x)
  · have := quick A l s x; omega

def codec (p : Cross.Grid) : Rise.Codec := ⟨p.s.w,p.s.B,p.D,p.s.hw,p.s.hb⟩

theorem codec_Q (p : Cross.Grid) : (codec p).Q = p.Q := (Nat.mul_assoc ..).symm

theorem cap_le (a : Nat) {b c : Nat} (h : b ≤ c) : min a b ≤ min a c := by omega

def up (p : Cross.Grid) (A : List Nat) (g i : Nat) := min p.F (p.s.top A (g*p.s.w) i)
def down (p : Cross.Grid) (A : List Nat) (g i : Nat) :=
  min p.F (p.s.top A (p.Q-1-i) (g*p.s.w))

theorem up_mono (p : Cross.Grid) (A : List Nat) (g i j : Nat) (h : i ≤ j) :
    up p A g i ≤ up p A g j :=
  cap_le _ (peak_mono A _ (Nat.mul_le_mul_right _ h))

theorem down_mono (p : Cross.Grid) (A : List Nat) (g i j : Nat) (h : i ≤ j) :
    down p A g i ≤ down p A g j :=
  cap_le _ (Contour.peak_left A (Nat.mul_le_mul_right _
    (Nat.sub_le_sub_left h _)) _)

def Capped (p : Cross.Grid) := p.F = p.groups

theorem up_row {p : Cross.Grid} (hc : Capped p) (A : List Nat) (g : Nat) :
    Rise.Row (up p A g) (codec p).B (codec p).F := by
  refine ⟨up_mono p A g,?_,fun i => Nat.le_trans (Nat.min_le_left _ _) (Nat.le_of_eq hc)⟩
  intro i j h
  have hx := right_lip A (g*p.s.w*p.s.B) (Nat.mul_le_mul_right p.s.B h)
  rw [← Nat.sub_mul] at hx
  change min p.F (peak A _ _) ≤ min p.F (peak A _ _)+(j-i)*p.s.B
  omega

theorem down_row {p : Cross.Grid} (hc : Capped p) (A : List Nat) (g : Nat) :
    Rise.Row (down p A g) (codec p).B (codec p).F := by
  refine ⟨down_mono p A g,?_,fun i => Nat.le_trans (Nat.min_le_left _ _) (Nat.le_of_eq hc)⟩
  intro i j h
  have hx := left_lip A (g*p.s.w*p.s.B) (Nat.mul_le_mul_right p.s.B
    (show p.Q-1-j ≤ p.Q-1-i by omega))
  rw [← Nat.sub_mul] at hx
  have := Nat.mul_le_mul_right p.s.B (by omega : p.Q-1-i-(p.Q-1-j) ≤ j-i)
  change min p.F (peak A _ _) ≤ min p.F (peak A _ _)+(j-i)*p.s.B
  omega

theorem up_arrival {p : Cross.Grid} {f : Nat} (hf : f ≤ p.F) (A : List Nat) (g : Nat) :
    threshold (codec p).Q (up p A g) f = p.destination A false f g := by
  rw [codec_Q]
  apply total_congr; intro i _
  apply congrArg bit
  unfold up
  exact decide_eq_decide.mpr (by omega)

theorem down_arrival {p : Cross.Grid} {f : Nat} (hf : f ≤ p.F) (A : List Nat) (g : Nat) :
    p.Q - threshold (codec p).Q (down p A g) f = p.destination A true f g := by
  rw [codec_Q]
  let x := threshold p.Q (down p A g) f
  let y := p.destination A true f g
  have hx : x ≤ p.Q := threshold_le _ _ _
  have hy : y ≤ p.Q := threshold_le _ _ _
  have he (i : Nat) (hi : i < p.Q) : i < y ↔ i < p.Q-x := by
    have hj : p.Q-1-i < p.Q := by omega
    have hu : x ≤ p.Q-1-i ↔ f ≤ down p A g (p.Q-1-i) :=
      threshold_spec (down_mono p A g) hj f
    rw [down,show p.Q-1-(p.Q-1-i) = i by omega] at hu
    have hv : i < y ↔ f ≤ p.s.top A i (g*p.s.w) := Cross.Grid.last_ok hi
    omega
  change p.Q-x = y
  by_cases hl : p.Q-x < y
  · have := he (p.Q-x) (by omega); omega
  by_cases hr : y < p.Q-x
  · have := he y (by omega); omega
  omega

end RangeMode.Tiny
