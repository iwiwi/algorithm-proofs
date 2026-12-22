module

public import RangeMode.Product
public import RangeMode.Totals

@[expose] public section

/-! Finite sums and dot products over the integers. -/
namespace RangeMode.Euclid
open Probe

theorem sum_add (n : Nat) (f g : VectorI) :
    sumI n (fun i => f i + g i) = sumI n f + sumI n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumI,sumI,sumI,ih]; omega

theorem sum_sub (n : Nat) (f g : VectorI) :
    sumI n (fun i => f i - g i) = sumI n f - sumI n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumI,sumI,sumI,ih]; omega

theorem sum_scale (n : Nat) (a : Int) (f : VectorI) :
    sumI n (fun i => a * f i) = a * sumI n f := by
  induction n with
  | zero => simp [sumI]
  | succ n ih => rw [sumI,sumI,ih,Int.mul_add]

theorem sum_times (n : Nat) (a : Int) (f : VectorI) :
    sumI n (fun i => f i * a) = sumI n f * a := by
  simp only [Int.mul_comm _ a,sum_scale]

theorem sum_const (n : Nat) (a : Int) : sumI n (fun _ => a) = (n : Int)*a := by
  induction n with
  | zero => simp [sumI]
  | succ n ih => rw [sumI,ih,Int.natCast_succ,Int.add_mul,Int.one_mul]

theorem sum_nat (n : Nat) (f : Nat → Nat) :
    sumI n (fun i => (f i : Int)) = (total n f : Int) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumI,total,ih,Int.natCast_add]

theorem sum_le {n : Nat} {f g : VectorI} (h : ∀ i < n, f i ≤ g i) :
    sumI n f ≤ sumI n g := by
  have ht := (sumI_positive (f := fun i => g i - f i)
    (fun i hi => Int.sub_nonneg_of_le (h i hi))).1
  rw [sum_sub] at ht
  omega

theorem sum_flip (n m : Nat) (f : Matrix) :
    sumI n (fun i => sumI m (f i)) = sumI m (fun j => sumI n (fun i => f i j)) := by
  induction n with
  | zero => simp [sumI,sum_const]
  | succ n ih => simp only [sumI,ih,sum_add]

theorem sum_single {i n : Nat} (hi : i < n) (x : Int) :
    sumI n (fun j => if i = j then x else 0) = x := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sumI]
    by_cases he : i = n
    · subst i
      rw [ite_eq_left rfl,sumI_congr (y := fun _ => 0) (fun j hj => ite_eq_right (by omega))]
      simp [sum_const]
    · rw [ite_eq_right he,ih (by omega),Int.add_zero]

theorem sq_nonneg (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := by omega
    have hs := Int.mul_nonneg h' h'
    rw [Int.neg_mul,Int.mul_neg,Int.neg_neg] at hs
    exact hs

theorem sq_pos {x : Int} (h : x ≠ 0) : 0 < x*x := by
  have hp := sq_nonneg x
  have he : x*x ≠ 0 := Int.mul_ne_zero h h
  omega

theorem norm_nn (n : Nat) (v : VectorI) : 0 ≤ dot n v v :=
  (sumI_positive (fun i _ => sq_nonneg (v i))).1

theorem zero_coord {n : Nat} {v : VectorI} (h : dot n v v = 0) (i : Nat) (hi : i < n) :
    v i = 0 := by
  by_cases he : v i = 0
  · exact he
  · have hx : 0 < dot n v v :=
      (sumI_positive (fun j _ => sq_nonneg (v j))).2.mpr ⟨i,hi,sq_pos he⟩
    omega

theorem dot_zero {n : Nat} {v : VectorI} (h : ∀ i < n, v i = 0) (x : VectorI) :
    dot n x v = 0 := by
  rw [dot,sumI_congr (y := fun _ => 0) (fun i hi => by rw [h i hi,Int.mul_zero])]
  simp [sum_const]

theorem sym (n : Nat) (x y : VectorI) : dot n x y = dot n y x := by
  unfold dot
  exact sumI_congr fun i _ => Int.mul_comm _ _

theorem dot_sub (n : Nat) (v f g : VectorI) (a b : Int) :
    dot n v (fun i => a*f i - b*g i) = a * dot n v f - b * dot n v g := by
  unfold dot
  rw [← sum_scale,← sum_scale,← sum_sub]
  exact sumI_congr fun _ _ => by grind

end RangeMode.Euclid
