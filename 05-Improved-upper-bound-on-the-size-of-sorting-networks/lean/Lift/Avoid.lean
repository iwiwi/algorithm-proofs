module

public import Lift.WeightsByType

/-! # Avoiding a marked zero followed by a marked one -/
@[expose] public section
namespace VariableTree
open DarbouxLog SubQuadraticSort SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb

namespace Profiles

namespace Sampling


variable {n k i : Nat} {p q : Rat}

/-- The unique forbidden ordered pair. -/
def avoid (c d : Color) : Rat :=
  if c=(false,true) ∧ d=(true,true) then 0 else 1

theorem avoid_nn (c d : Color) : 0 ≤ avoid c d := by unfold avoid; split <;> decide

/-- In a mixed comparison whose zero and one are both marked,
exactly one of the two orders is forbidden. -/
theorem mean_avoid (p q r s : Rat) :
    meanMixed (matrix (marking p q r s) avoid) =
    (1-p+p*r)*(1-q+q*s) - (p*r)*(q*s)/2 := by
  simp [meanMixed,matrix,entry,marking,avoid,Rat.div_def]
  have : (2:Rat)⁻¹ * 2=1 := by decide +kernel
  grind

theorem pure_avoid (p q r s : Rat) :
    matrix (marking p q r s) avoid false false = (1-p+p*r)^2 ∧
    matrix (marking p q r s) avoid true true = (1-q+q*s)^2 := by
  constructor <;> simp [matrix,entry,marking,avoid,Rat.pow_succ,Rat.pow_zero] <;> grind

def base (u p : Rat) := 1-u*p/2

theorem base_range {u v : Rat} (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    1/2 ≤ base u v ∧ base u v ≤ 1 := by
  have := cap_mul hu' hv' hu hv
  have := rat_mul_nonneg hu hv
  unfold base; grind

theorem base_pos {u v : Rat} (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    0 < base u v := by
  have := (base_range hu hu' hv hv').1; grind

theorem powered {r v : Rat} {a b K : Nat} (hu : Ratio b K r) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hv : 0 ≤ v) (hv' : v ≤ 1) (he : a+b=K) :
    let z := (base r v)⁻¹
    (1-p+p*z)^a * (1-p+p*z-p*z*v/2)^b ≤ 1 := by
  let z := (base r v)⁻¹
  have hp₀ := base_pos hu.nn hu.le hv hv'
  have hz : 0 < z := Rat.inv_pos.mpr hp₀
  have hi : z*(1-r*v/2)=1 := Rat.inv_mul_cancel _ (by grind : base r v ≠ 0)
  have h₁ : 0 < 1-p+p*z := by
    have := rat_mul_nonneg hp (Rat.le_of_lt hz)
    by_cases h : p=1
    · rw [h]; grind
    · grind
  have h₂ : 0 < 1-p+p*z-p*z*v/2 := by
    have := Rat.mul_le_mul_of_nonneg_left hv' (rat_mul_nonneg hp (Rat.le_of_lt hz))
    have := rat_mul_nonneg hp (Rat.le_of_lt hz)
    grind
  apply geometric h₁ h₂
  have hh := hu.eq
  have he' : (a:Rat)+b=K := by rw [← Rat.natCast_add,he]
  have hi' := congrArg (fun w : Rat => (K:Rat)*p*w) hi
  have heq : (a:Rat)*((1-p+p*z)-1)+b*((1-p+p*z-p*z*v/2)-1) =
      ((a:Rat)+b)*p*(z-1) - b*p*z*v/2 := by grind
  rw [heq,he',← hh]; grind

structure Legal (n k i : Nat) : Prop where
  left : 2*i ≤ k
  right : k ≤ n+i

theorem Legal.z {n k i : Nat} (h : Legal n k i) : k-2*i ≤ 2*n-k := by
  obtain ⟨_,_⟩ := h; omega

theorem Legal.plain {n k i : Nat} (h : Legal n k i) : 2*(n+i-k)+(k-2*i)=2*n-k := by
  obtain ⟨_,_⟩ := h; omega

theorem Legal.full {n k i : Nat} (h : Legal n k i) : 2*i+(k-2*i)=k := by
  obtain ⟨_,_⟩ := h; omega

def avoidZero (n k i : Nat) (q : Rat) := base (fraction (k-2*i) (2*n-k)) q
def avoidOne (k i : Nat) (p : Rat) := base (fraction (k-2*i) k) p

theorem one_power (j : Nat) : (1:Rat)^j=1 := by
  induction j with
  | zero => exact Rat.pow_zero _
  | succ j ih => rw [Rat.pow_succ,ih,Rat.mul_one]

theorem iter_power (x : Rat) (s j : Nat) : (x^s)^j = x^(s*j) := by
  induction j with
  | zero => rw [Nat.mul_zero,Rat.pow_zero,Rat.pow_zero]
  | succ j ih => rw [Nat.mul_succ,Rat.pow_succ (x^s) j,power_sum x (s*j) s,ih]

theorem total_zero (h : Legal n k i)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    total (matrix (marking p q (avoidZero n k i q)⁻¹ 1) avoid) n k i ≤ 1 := by
  have ha := powered (ratio h.z) hp hp' hq hq' h.plain
  rw [total,(pure_avoid _ _ _ _).1,(pure_avoid _ _ _ _).2,mean_avoid,Rat.mul_one,
    show 1-q+q=1 by grind,Rat.mul_one]
  rw [show (1:Rat)^2=1 by decide +kernel,one_power,Rat.mul_one,iter_power]
  exact ha

theorem total_one (h : Legal n k i)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    total (matrix (marking p q 1 (avoidOne k i p)⁻¹) avoid) n k i ≤ 1 := by
  have ha := powered (ratio (Nat.sub_le k (2*i))) hq hq' hp hp' h.full
  rw [total,(pure_avoid _ _ _ _).1,(pure_avoid _ _ _ _).2,mean_avoid,Rat.mul_one,
    show 1-p+p=1 by grind,Rat.one_mul]
  rw [show (1:Rat)^2=1 by decide +kernel,one_power,Rat.one_mul,iter_power]
  rw [Rat.mul_comm, Rat.mul_comm p (q*_)]
  exact ha



theorem inverse_bound {x y z : Rat} {k : Nat} (hz : 0 < z) (hx : (z⁻¹)^k*x ≤ y) :
    x ≤ y*z^k := by
  have hi : z^k*(z⁻¹)^k=1 := by
    rw [← power_product,Rat.mul_inv_cancel _ (by grind),one_power]
  have hh := Rat.mul_le_mul_of_nonneg_left hx (Rat.le_of_lt (Rat.pow_pos (n:=k) hz))
  rw [← Rat.mul_assoc,hi,Rat.one_mul,Rat.mul_comm (z^k)] at hh
  exact hh

theorem zero_count (x : Row n) : occ x (false,true) ≤ n-weight (bits x) := by
  have := color_zeros x; omega

theorem one_count (x : Row n) : occ x (true,true) ≤ weight (bits x) := by
  have := color_ones x; omega

def zeroGain (n k i B : Nat) := avoidZero n k i (fraction B k)
def oneGain (n k i A : Nat) := avoidOne k i (fraction A (2*n-k))

theorem zero_gain (h : Legal n k i) (B : Nat) (hb : B ≤ k) :
    1/2 ≤ zeroGain n k i B ∧ zeroGain n k i B ≤ 1 :=
  base_range (ratio h.z).nn (ratio h.z).le (ratio hb).nn (ratio hb).le

theorem one_gain (_h : Legal n k i) (A : Nat) (ha : A ≤ 2*n-k) :
    1/2 ≤ oneGain n k i A ∧ oneGain n k i A ≤ 1 :=
  base_range (ratio (Nat.sub_le _ _)).nn (ratio (Nat.sub_le _ _)).le (ratio ha).nn (ratio ha).le

def ordinary (n k i : Nat) := loss (2*n) k * transition n k i

theorem ordinary_nn (n k i : Nat) : 0 ≤ ordinary n k i :=
  rat_mul_nonneg (loss_nn _ _) (transition_nn _ _ _)

theorem avoid_zeros (x : Row (2*n)) (h : Legal n (weight (bits x)) i) :
    fixed x avoid i ≤ ordinary n (weight (bits x)) i *
      (zeroGain n (weight (bits x)) i (occ x (true,true)))^(occ x (false,true)) := by
  have hp := ratio (zero_count x)
  have hq := ratio (one_count x)
  have hz : 0 < zeroGain n (weight (bits x)) i (occ x (true,true)) := by
    have := (zero_gain h _ hq.count).1; grind
  apply inverse_bound hz
  have ht := tilted x avoid_nn hp hq (Rat.le_of_lt (Rat.inv_pos.mpr hz)) (by decide : (0:Rat) ≤ 1) i
  rw [one_power,Rat.mul_one,← Rat.mul_assoc (loss _ _)] at ht
  apply Rat.le_trans ht
  have hh := Rat.mul_le_mul_of_nonneg_left (total_zero h hp.nn hp.le hq.nn hq.le)
    (ordinary_nn n (weight (bits x)) i)
  rw [Rat.mul_one] at hh; exact hh

theorem avoid_ones (x : Row (2*n)) (h : Legal n (weight (bits x)) i) :
    fixed x avoid i ≤ ordinary n (weight (bits x)) i *
      (oneGain n (weight (bits x)) i (occ x (false,true)))^(occ x (true,true)) := by
  have hp := ratio (zero_count x)
  have hq := ratio (one_count x)
  have hz : 0 < oneGain n (weight (bits x)) i (occ x (false,true)) := by
    have := (one_gain h _ hp.count).1; grind
  apply inverse_bound hz
  have ht := tilted x avoid_nn hp hq (by decide : (0:Rat) ≤ 1) (Rat.le_of_lt (Rat.inv_pos.mpr hz)) i
  rw [one_power,Rat.one_mul,← Rat.mul_assoc (loss _ _)] at ht
  apply Rat.le_trans ht
  have hh := Rat.mul_le_mul_of_nonneg_left (total_one h hp.nn hp.le hq.nn hq.le)
    (ordinary_nn n (weight (bits x)) i)
  rw [Rat.mul_one] at hh; exact hh

end Sampling
end Profiles
end VariableTree
