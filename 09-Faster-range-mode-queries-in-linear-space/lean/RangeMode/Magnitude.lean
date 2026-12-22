module

public import RangeMode.Tradeoff

@[expose] public section

/-! Signed word bounds for the algebraic part. This also checks the
range of the row, column and inner addresses used during encoding. -/
namespace RangeMode

def Bounded (X : Matrix) (n d F : Nat) : Prop :=
  ∀ i < n, ∀ j < d, (X i j).natAbs ≤ F

theorem sum_bound {f : VectorI} {F n : Nat} (h : ∀ i < n, (f i).natAbs ≤ F) :
    (sumI n f).natAbs ≤ n*F := by
  induction n with
  | zero => simp [sumI]
  | succ n ih =>
    rw [sumI,Nat.succ_mul]
    exact Nat.le_trans (Int.natAbs_add_le _ _)
      (Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega)))

theorem entry_bound {X Y : Matrix} {n d m F i j : Nat}
    (hX : Bounded X n d F) (hY : Bounded Y m d F) (hi : i < n) (hj : j < m) :
    (entry d X Y i j).natAbs ≤ d * (F*F) := by
  apply sum_bound
  intro z hz
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul (hX i hi z hz) (hY j hj z hz)

namespace Rule
open Digits

def scale (m : Nat) := 6*(m+1)

theorem scale_pos (m : Nat) : 0 < scale m := Nat.mul_pos (by decide) (Nat.succ_pos _)

theorem tile_bound {X : Matrix} {n d F stride i z : Nat}
    (hx : Bounded X (n*stride) (2*d) F) (hi : i < n) (hz : z < d) :
    Bounded (tile X stride i z) stride 2 F := by
  intro a ha b hb
  exact hx _ (pair_lt hi ha) _ (by omega)

theorem left_bound {m a b F : Nat} {X : Matrix}
    (hx : Bounded X (rowSize m) 2 F) (ha : a < 2^(m+1)) :
    (leftForm m X a b).natAbs ≤ (m+1) * F := by
  apply sum_bound
  intro l hl
  have hidx : pair (2^m) l (del 2 l a) < rowSize m :=
    pair_lt hl (del_lt (by decide) (by omega) ha)
  unfold leftAtom signed extendU
  split <;> split
  · exact hx _ hidx _ (by assumption)
  · simp
  · rw [Int.natAbs_neg]; exact hx _ hidx _ (by assumption)
  · simp

theorem right_bound {m a b F : Nat} {Y : Matrix}
    (hy : Bounded Y (colSize m) 2 F) (hb : b < 4^(m+1)) :
    (rightForm m Y a b).natAbs ≤ (m+1) * (2*F) := by
  apply sum_bound
  intro l hl
  have hidx : del 4 l b < colSize m := del_lt (by decide) (by omega) hb
  unfold rightAtom masked extendV
  split
  · split
    · rename_i h
      have ht := hy _ hidx _ h; omega
    · rw [Int.natAbs_neg]
      apply Nat.le_trans (Int.natAbs_add_le _ _)
      have h0 := hy _ hidx 0 (by decide)
      have h1 := hy _ hidx 1 (by decide)
      omega
  · simp

theorem privateL_bound {m h u v F : Nat} {X : Matrix}
    (hx : Bounded X (rowSize m) 2 F) (hh : h ≤ m) (hu : u < 2^m) :
    (privateL m X h u v).natAbs ≤ scale m * F := by
  unfold privateL lineL
  apply Nat.le_trans (Int.natAbs_add_le _ _)
  apply Nat.le_trans (Nat.add_le_add
    (left_bound hx (ins_lt (by decide : 0 < 2) hh hu))
    (left_bound hx (ins_lt (by decide : 1 < 2) hh hu)))
  rw [scale,Nat.mul_assoc]; omega

theorem privateR_bound {m h u v F : Nat} {Y : Matrix}
    (hy : Bounded Y (colSize m) 2 F) (hh : h ≤ m) (hv : v < 4^m) :
    (privateR m Y h u v).natAbs ≤ scale m * F := by
  unfold privateR lineR
  apply Nat.le_trans (Int.natAbs_add_le _ _)
  apply Nat.le_trans (Nat.add_le_add (Int.natAbs_add_le _ _) (Nat.le_refl _))
  apply Nat.le_trans (Nat.add_le_add (Nat.add_le_add
    (right_bound hy (ins_lt (by decide : 0 < 4) hh hv))
    (right_bound hy (ins_lt (by decide : 1 < 4) hh hv)))
    (right_bound hy (ins_lt (by decide : 2 < 4) hh hv)))
  exact Nat.le_of_eq (by unfold scale; grind)

theorem private_inputs {m n p d F id : Nat} {X Y : Matrix}
    (hx : Bounded X (n*rowSize m) (2*d) F) (hy : Bounded Y (p*colSize m) (2*d) F)
    (hi : id < privateCount m) :
    Bounded (PL m X id) n d (scale m * F) ∧ Bounded (PR m Y id) p d (scale m * F) := by
  have hr := high_ok ((Nat.div_lt_iff_lt_mul (col_pos m)).mpr hi)
  constructor
  · intro i hi' z hz
    exact privateL_bound (tile_bound hx hi' hz) hr (low_ok _ _)
  · intro j hj z hz
    exact privateR_bound (tile_bound hy hj hz) hr (Nat.mod_lt _ (col_pos m))

theorem shared_inputs {m n p d F id : Nat} {X Y : Matrix}
    (hx : Bounded X (n*rowSize m) (2*d) F) (hy : Bounded Y (p*colSize m) (2*d) F)
    (hi : id < common m) :
    Bounded (SL m X id) n d (scale m * F) ∧ Bounded (SR m Y id) p d (scale m * F) := by
  have hp : 0 < 4^(m+1) := Nat.pow_pos (by decide)
  have ha : id/4^(m+1) < 2^(m+1) := (Nat.div_lt_iff_lt_mul hp).mpr hi
  constructor
  · intro i hi' z hz
    apply Nat.le_trans (left_bound (tile_bound hx hi' hz) ha)
    rw [scale,Nat.mul_assoc]
    omega
  · intro j hj z hz
    apply Nat.le_trans (right_bound (tile_bound hy hj hz) (Nat.mod_lt id hp))
    rw [scale,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)

end Rule
end RangeMode
