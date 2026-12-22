module

public import RangeMode.Rows

@[expose] public section

/-! Converting the concrete Karingula--Lovett peels to the tile interface. -/
namespace RangeMode.Bulk
open Rule Digits

namespace Linear

theorem atPos {R D i j : Nat} (hi : i < R) (hj : j < D) :
    Linear R D (fun X => X i j) :=
  ⟨fun _ _ he => he i hi j hj,fun _ _ _ => rfl⟩

theorem zero (R D : Nat) : Linear R D (fun _ => 0) :=
  ⟨fun _ _ _ => rfl,fun _ _ _ => by simp⟩

theorem plus {R D : Nat} {f g : Matrix → Int} (hf : Linear R D f) (hg : Linear R D g) :
    Linear R D (fun X => f X + g X) := by
  constructor
  · intro X Y he; rw [hf.ext X Y he,hg.ext X Y he]
  · intro a X Y; rw [hf.add,hg.add,Int.mul_add]; omega

theorem neg {R D : Nat} {f : Matrix → Int} (hf : Linear R D f) :
    Linear R D (fun X => -(f X)) := by
  constructor
  · intro X Y he; rw [hf.ext X Y he]
  · intro a X Y; rw [hf.add,Int.mul_neg]; omega

theorem total {R D n : Nat} {f : Nat → Matrix → Int} (hf : ∀ i < n, Linear R D (f i)) :
    Linear R D (fun X => sumI n (fun i => f i X)) := by
  induction n with
  | zero => exact zero R D
  | succ n ih => exact plus (ih (fun i hi => hf i (by omega))) (hf n (by omega))

theorem left {m a : Nat} (ha : a < 2^(m+1)) (b : Nat) :
    Linear (rowSize m) 2 (fun X => leftForm m X a b) := by
  apply total
  intro i hi
  have hr : pair (2^m) i (del 2 i a) < rowSize m :=
    pair_lt hi (del_lt (by decide) (by omega) ha)
  unfold leftAtom signed extendU
  by_cases hj : Digits.get 4 i b < 2
  · simp only [ite_eq_left hj]
    split
    · exact atPos hr hj
    · exact neg (atPos hr hj)
  · simp only [ite_eq_right hj,Int.neg_zero,ite_self]
    exact zero _ _

theorem right {m b : Nat} (hb : b < 4^(m+1)) (a : Nat) :
    Linear (colSize m) 2 (fun X => rightForm m X a b) := by
  apply total
  intro i hi
  have hr : del 4 i b < colSize m := del_lt (by decide) (by omega) hb
  unfold rightAtom masked extendV
  split
  · split
    · exact atPos hr (by assumption)
    · exact neg (plus (atPos hr (by decide)) (atPos hr (by decide)))
  · exact zero _ _

theorem ownLeft {m h u : Nat} (hh : h ≤ m) (hu : u < 2^m) (v : Nat) :
    Linear (rowSize m) 2 (fun X => privateL m X h u v) :=
  plus (left (ins_lt (by decide : 0 < 2) hh hu) _) (left (ins_lt (by decide : 1 < 2) hh hu) _)

theorem ownRight {m h v : Nat} (hh : h ≤ m) (hv : v < colSize m) (u : Nat) :
    Linear (colSize m) 2 (fun X => privateR m X h u v) :=
  plus (plus (right (ins_lt (by decide : 0 < 4) hh hv) _)
    (right (ins_lt (by decide : 1 < 4) hh hv) _))
    (right (ins_lt (by decide : 2 < 4) hh hv) _)

end Linear

def count (m : Nat) := privateCount m + common m
theorem count_pos (m : Nat) : 0 < count m :=
  Nat.lt_of_lt_of_le (private_pos m) (Nat.le_add_right _ _)

def left (m : Nat) : Tile where
  R := rowSize m
  D := 2
  M := count m
  f := fun u X =>
    if u < privateCount m then
      privateL m X (highDigit m (u/colSize m)) (lowDigits m (u/colSize m)) (u%colSize m)
    else
      leftForm m X ((u-privateCount m)/4^(m+1)) ((u-privateCount m)%4^(m+1))
  hr := row_pos m
  hd := by decide
  hm := count_pos m
  linear := by
    intro u hu
    by_cases h : u < privateCount m
    · simp only [ite_eq_left h]
      exact Linear.ownLeft (high_ok ((Nat.div_lt_iff_lt_mul (col_pos m)).mpr h)) (low_ok _ _) _
    · simp only [ite_eq_right h]
      have he : u - privateCount m < common m := by unfold count at hu; omega
      exact Linear.left ((Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr he) _

def right (m : Nat) : Tile where
  R := colSize m
  D := 2
  M := count m
  f := fun u X =>
    if u < privateCount m then
      privateR m X (highDigit m (u/colSize m)) (lowDigits m (u/colSize m)) (u%colSize m)
    else
      rightForm m X ((u-privateCount m)/4^(m+1)) ((u-privateCount m)%4^(m+1))
  hr := col_pos m
  hd := by decide
  hm := count_pos m
  linear := by
    intro u _
    by_cases h : u < privateCount m
    · simp only [ite_eq_left h]
      exact Linear.ownRight (high_ok ((Nat.div_lt_iff_lt_mul (col_pos m)).mpr h))
        (Nat.mod_lt _ (col_pos m)) _
    · simp only [ite_eq_right h]
      exact Linear.right (Nat.mod_lt _ (Nat.pow_pos (by decide))) _

theorem window_two (X : Matrix) (R i z : Nat) : window X R 2 i z = tile X R i z := by
  funext a b
  simp only [window,tile,pair,Nat.mul_comm z 2]

theorem left_private {m u : Nat} (hu : u < privateCount m) (X : Matrix) :
    (left m).step u X = PL m X u := by
  funext i z
  simp only [Tile.step,left,hu,ite_true,PL,ownL,window_two]

theorem right_private {m u : Nat} (hu : u < privateCount m) (X : Matrix) :
    (right m).step u X = PR m X u := by
  funext i z
  simp only [Tile.step,right,hu,ite_true,PR,ownR,window_two]

theorem left_shared (m u : Nat) (X : Matrix) :
    (left m).step (privateCount m + u) X = SL m X u := by
  funext i z
  simp only [Tile.step,left,ite_eq_right (Nat.not_lt_of_ge (Nat.le_add_right _ _)),
    Nat.add_sub_cancel_left,SL,shareL,window_two]

theorem right_shared (m u : Nat) (X : Matrix) :
    (right m).step (privateCount m + u) X = SR m X u := by
  funext i z
  simp only [Tile.step,right,ite_eq_right (Nat.not_lt_of_ge (Nat.le_add_right _ _)),
    Nat.add_sub_cancel_left,SR,shareR,window_two]

end RangeMode.Bulk
