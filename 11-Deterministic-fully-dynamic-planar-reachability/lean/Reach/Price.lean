module
public import Reach.Subsequence

@[expose] public section

/-! Logarithmic recursion depth and explicitly charged merge trees. -/
namespace Reach.Same

def mantissa (m : Nat) := 8*m / 2^m.log2
def depth (m : Nat) := 8*m.log2 + mantissa m
def rows (m : Nat) := 2*depth m + 3

theorem lower_mantissa {m : Nat} (pos : m ≠ 0) : 8 ≤ mantissa m :=
  (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr
     (Nat.mul_le_mul_left 8 (Nat.log2_self_le pos))

theorem higher_mantissa (m : Nat) : mantissa m < 16 := by
  have b := Nat.lt_log2_self (n := m)
  rw [Nat.pow_succ] at b
  exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr (by omega)

theorem decrease {m k : Nat} (big : 4 ≤ m) (step : k ≤ m - m/4) :
    depth k < depth m := by
  have norm := Nat.log2_self_le (n := m) (by omega)
  have le : k.log2 ≤ m.log2 := by
    by_cases zero : k = 0
    · simp [zero]
    · apply (Nat.le_log2 (by omega)).mpr
      exact Nat.le_trans (Nat.log2_self_le zero) (by omega)
  unfold depth
  by_cases eq : k.log2 = m.log2
  · rw [eq]
    apply Nat.add_lt_add_left
    unfold mantissa
    rw [eq]
    have e : 0 < 2^m.log2 := Nat.pow_pos (by decide)
    have cut : 2^m.log2 + 8*k ≤ 8*m := by omega
    have payment := Nat.div_mul_le_self (8*k) (2^m.log2)
    apply Nat.lt_of_succ_le
    rw [Nat.le_div_iff_mul_le e,Nat.succ_mul]
    omega
  · have a := lower_mantissa (m := m) (by omega)
    have b := higher_mantissa k
    omega

theorem rows_log (m : Nat) : rows m ≤ 16*m.log2 + 33 := by
  have := higher_mantissa m
  unfold rows depth
  omega

/-- Work measured in the number of words in the incoming graphs.
The implementation owes the per-scan unit cost. This relation permits
unbalanced splits and no decrease in graph size along a single branch. -/
inductive Scans (K : Nat) : Nat → Nat → Nat → Prop where
  | finish {m g w} : w ≤ K*g → Scans K m g w
  | split {m g x y a b left right own} :
    4 ≤ m → x ≤ m-m/4 → y ≤ m-m/4 → a+b ≤ g → own ≤ K*g →
    Scans K x a left → Scans K y b right →
    Scans K m g (own+left+right)

theorem total_work {K m g t : Nat} (c : Scans K m g t) :
    t ≤ (depth m+1)*(K*g) := by
  induction c with
  | finish a => exact Nat.le_trans a (Nat.le_mul_of_pos_left _ (by omega))
  | @split m g x y a b left right own big u v small fee _ _ ih jh =>
    have l := Nat.le_trans ih (Nat.mul_le_mul_right _ (decrease big u))
    have r := Nat.le_trans jh (Nat.mul_le_mul_right _ (decrease big v))
    have more := Nat.mul_le_mul_left (depth m) (Nat.mul_le_mul_left K small)
    rw [Nat.mul_add,Nat.mul_add] at more
    rw [Nat.succ_mul]
    omega

theorem scan_bound {K m g t : Nat} (c : Scans K m g t) :
    t ≤ (8*m.log2+16)*(K*g) := by
  have := higher_mantissa m
  exact Nat.le_trans (total_work c) (Nat.mul_le_mul_right _ (by unfold depth; omega))

end Reach.Same
