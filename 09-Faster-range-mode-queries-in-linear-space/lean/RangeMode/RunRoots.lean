module

public import RangeMode.Euclid

@[expose] public section

/-! Integer interpolation. For each digit sum s select the polynomial
with roots 2^i at all other points. -/
namespace RangeMode.Run.Roots
open Euclid

def point (j : Nat) : Int := 2^j

theorem point_mul (j k : Nat) : point (j+k) = point j * point k := Int.pow_add _ _ _

theorem distinct {j k : Nat} (h : j ≠ k) : point j - point k ≠ 0 := by
  intro he
  have ht : point j = point k := by omega
  unfold point at ht
  have hu : (↑(2^j : Nat) : Int) = ↑(2^k : Nat) := by
    simpa [Int.natCast_pow] using ht
  exact h ((Nat.pow_right_inj (by decide : 1 < 2)).mp (Int.natCast_inj.mp hu))

def shift (f : VectorI) : VectorI
  | 0 => 0
  | j+1 => f j

def coeff (s : Nat) : Nat → VectorI
  | 0 => fun j => if j = 0 then 1 else 0
  | r+1 =>
    let f := coeff s r
    if r = s then f else fun j => shift f j - f j * point r

theorem supported (s r j : Nat) (h : r < j) : coeff s r j = 0 := by
  induction r generalizing j with
  | zero => simp [coeff,show j ≠ 0 by omega]
  | succ r ih =>
    cases j with
    | zero => omega
    | succ j =>
      simp only [coeff]
      split
      · exact ih _ (by omega)
      · simp [shift,ih j (by omega),ih (j+1) (by omega)]

theorem sum_head (r : Nat) (f : VectorI) :
    sumI (r+1) f = f 0 + sumI r (fun i => f (i+1)) := by
  induction r with
  | zero => simp [sumI]
  | succ r ih =>
    rw [sumI,ih,sumI,Int.add_assoc]

def val (r s x : Nat) := sumI (r+1) fun t => coeff s r t * point (t*x)

theorem eval_shift (r s x : Nat) :
    sumI (r+2) (fun t => shift (coeff s r) t * point (t*x)) = val r s x * point x := by
  rw [sum_head (r+1)]
  simp only [shift,Int.zero_mul,Int.zero_add,Nat.succ_mul,point_mul,← Int.mul_assoc,sum_times,val]

theorem eval_scale (r s x : Nat) :
    sumI (r+2) (fun t => coeff s r t * point (t*x)) = val r s x := by
  rw [sumI,supported s r _ (by omega),Int.zero_mul,Int.add_zero]; rfl

theorem step (r s x : Nat) :
    val (r+1) s x = if r = s then val r s x else val r s x * (point x-point r) := by
  rw [val]
  by_cases h : r = s
  · simp only [coeff,ite_eq_left h,eval_scale]
  simp only [coeff,ite_eq_right h,Int.sub_mul]
  rw [sum_sub,eval_shift,Int.mul_sub]
  have he : sumI (r+2) (fun t => coeff s r t * point r * point (t*x)) =
      val r s x * point r := by
    simp only [Int.mul_right_comm _ (point r) (point (_*x)),sum_times,eval_scale]
  rw [he]

theorem other {r s x : Nat} (hx : x < r) (hd : x ≠ s) : val r s x = 0 := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [step]
    by_cases he : x = r
    · subst x; simp [hd]
    · simp [ih (by omega)]

theorem self (r s : Nat) : val r s s ≠ 0 := by
  induction r with
  | zero => simp [val,sumI,coeff,point]
  | succ r ih =>
    rw [step]
    split
    · exact ih
    · rename_i h
      exact Int.mul_ne_zero ih (distinct (Ne.symm h))

end RangeMode.Run.Roots
