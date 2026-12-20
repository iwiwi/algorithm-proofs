module

public import Lift.Middle

/-! # The conditional price of one side -/
@[expose] public section
namespace VariableTree
open DarbouxLog SubQuadraticSort SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb

namespace Profiles

namespace Sampling


variable {d m j n : Nat}

theorem mean_le {f g : Shuffle n → Rat} (h : ∀ π ∈ perms n, f π ≤ g π) :
    mean f ≤ mean g :=
  rat_div_le_div_of_pos_right (sumListRat_mono h) (rat_natCast_pos (fact_pos n))

theorem mean_eq {f g : Shuffle n → Rat} (h : ∀ π ∈ perms n, f π = g π) :
    mean f = mean g := by rw [mean,mean,sumListRat_congr h]

theorem mean_smul (c : Rat) (f : Shuffle n → Rat) :
    mean (fun π => c*f π) = c*mean f := by
  rw [mean,mean,sumListRat_smul,Rat.div_def,Rat.div_def,Rat.mul_assoc]

theorem mean_nn {f : Shuffle n → Rat} (h : ∀ π, 0≤ f π) : 0 ≤ mean f := by
  rw [mean,Rat.div_def]
  exact rat_mul_nonneg (sum_zero_le _ _ h) (Rat.le_of_lt (Rat.inv_pos.mpr (rat_natCast_pos (fact_pos n))))

theorem below_mean {p q : DataAt j} (hp : feasible d m p) (hq : feasible d m q)
    (hj : j ≤ 1) (x y : Word (2*width (d+j) m)) (h : Under x y)
    (he : weight x = load p + load q) :
    mean (below d m p q x y) ≤ (paid d m p * paid d m q) *
      fixed (lows x y) (toll (lowV d m p) (lowW d m p q)) (load p) := by
  rw [fixed,← mean_smul]
  apply mean_le; intro π hπ
  by_cases ha : weight (leftHalf (x ∘ π)) = load p
  · have hb := ((reading_sum hπ he).mpr ha).2
    have hi : reading (bits (lows x y ∘ π)) = load p := ha
    rw [ind_of hi,Rat.mul_one]
    exact below_le hp hq hj x y h π ha hb
  · have hi : reading (bits (lows x y ∘ π)) ≠ load p := ha
    dsimp only [below]
    rw [endpoint_zero p _ _ _ ha,ind_not hi,Rat.mul_zero,Rat.mul_zero,Rat.zero_mul,Rat.mul_zero]
    exact Rat.le_refl

theorem above_mean {p q : DataAt j} (hp : feasible d m p) (hq : feasible d m q)
    (hj : j ≤ 1) (x y : Word (2*width (d+j) m)) (h : Under x y)
    (he : weight y = load p + load q) :
    mean (above d m p q x y) ≤ (paid d m p * paid d m q) *
      fixed (highs x y) (toll (highV d m q) (highW d m p q)) (load p) := by
  rw [fixed,← mean_smul]
  apply mean_le; intro π hπ
  by_cases ha : weight (leftHalf (y ∘ π)) = load p
  · have hb := ((reading_sum hπ he).mpr ha).2
    have hi : reading (bits (highs x y ∘ π)) = load p := ha
    rw [ind_of hi,Rat.mul_one]
    exact above_le hp hq hj x y h π ha hb
  · have hi : reading (bits (highs x y ∘ π)) ≠ load p := ha
    dsimp only [above]
    rw [endpoint_zero p _ _ _ ha,ind_not hi,Rat.mul_zero,Rat.mul_zero,Rat.zero_mul,Rat.mul_zero]
    exact Rat.le_refl

/-- z is the ratio of holes to the number of zeros or ones
at the parent, adjusted for the side. Recover it from f=Z/K
by z=f/(2-f). -/
def zed (K Z : Nat) := fraction Z (2*K-Z)

def chosen (K Z : Nat) (v : Rat) : Rat :=
  let z := zed K Z
  (1+z*(1+(1-z)/8))/(1-z*(1-2*v))

theorem chosen_ge {K Z : Nat} {v : Rat} (hz : Z ≤ K) (hv : 0<v) (hv' : v ≤ 1/2) :
    1 ≤ chosen K Z v := by
  let z := zed K Z
  have hr : Ratio Z (2*K-Z) z := ratio (by omega)
  have ha := hr.nn
  have hb := hr.le
  have hc := rat_mul_nonneg ha (by grind : 0 ≤ 1-2*v)
  have hd := rat_mul_le_mul_of_nonneg_right hb (by grind : 0 ≤ 1-2*v)
  have he : 0 < 1-z*(1-2*v) := by grind
  have hf := rat_mul_nonneg ha (by grind : 0 ≤ 1+(1-z)/8)
  apply Rat.le_of_mul_le_mul_right _ he
  change 1 * _ ≤ ((1+z*(1+(1-z)/8))/(1-z*(1-2*v))) * _
  rw [rat_div_mul_cancel (by grind)]; grind

def lowSide (d m : Nat) (p q : DataAt j) (Z : Nat) :=
  let n := width (d+j) m
  let k := load p+load q
  let K := 2*n-k
  let v := lowV d m p
  paid d m p * paid d m q * charge n k (load p) K Z (n+load p-k) v (lowW d m p q) (chosen K Z v)

def highSide (d m : Nat) (p q : DataAt j) (Z : Nat) :=
  let n := width (d+j) m
  let k := load p+load q
  let v := highV d m q
  paid d m p * paid d m q * charge n k (load p) k Z (load p) v (highW d m p q) (chosen k Z v)

theorem low_side {p q : DataAt j} (hp : feasible d m (.fork p q)) (hj : j ≤ 1)
    (x y : Word (2*width (d+j) m)) (h : Under x y)
    (he : weight x = load p + load q) :
    mean (below d m p q x y) ≤ lowSide d m p q (weight y-weight x) := by
  obtain ⟨hu,hv,hl⟩ := hp
  obtain ⟨ha,hb,hc,hd⟩ := low_range hu hv
  have hz := Nat.sub_le_sub_right (weight_le _ y) (weight x)
  have hm := second_low x y h (j:=load p)
    (by rw [he]; exact hl) ⟨ha,by grind,hc,hd,chosen_ge hz ha hb⟩
  apply Rat.le_trans (below_mean hu hv hj x y h he)
  apply Rat.mul_le_mul_of_nonneg_left _ (rat_mul_nonneg (paid_nn _ _ _) (paid_nn _ _ _))
  rw [← he]
  exact hm

theorem high_side {p q : DataAt j} (hp : feasible d m (.fork p q)) (hj : j ≤ 1)
    (x y : Word (2*width (d+j) m)) (h : Under x y)
    (he : weight y = load p + load q) :
    mean (above d m p q x y) ≤ highSide d m p q (weight y-weight x) := by
  obtain ⟨hu,hv,hl⟩ := hp
  obtain ⟨ha,hb,hc,hd⟩ := high_range hu hv
  have hz := Nat.sub_le (weight y) (weight x)
  have hm := second_high x y h (j:=load p)
    (by rw [he]; exact hl) ⟨ha,by grind,hc,hd,chosen_ge hz ha hb⟩
  apply Rat.le_trans (above_mean hu hv hj x y h he)
  apply Rat.mul_le_mul_of_nonneg_left _ (rat_mul_nonneg (paid_nn _ _ _) (paid_nn _ _ _))
  rw [← he]
  exact hm

end Sampling
end Profiles
end VariableTree
