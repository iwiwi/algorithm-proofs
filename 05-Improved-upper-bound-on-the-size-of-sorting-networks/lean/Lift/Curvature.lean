module

public import Lift.Chord

/-! # The quadratic estimate for mixed pairs -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

def bend (z : Rat) := 1+z*(1+(1-z)/8)
def shape (z : Rat) := 4*z/(1+z)^2
def piece (z : Rat) := z/(2*(1+z))

variable {K Z s l : Nat} {z u v w R : Rat}

theorem bend_bounds (hz : 0 ≤ z) (hz' : z ≤ 1) : 1 ≤ bend z ∧ bend z ≤ 2 := by
  have ha := rat_mul_nonneg hz (show 0 ≤ 1+(1-z)/8 by grind)
  have hb := rat_mul_nonneg (show 0 ≤ 1-z by grind) (show 0 ≤ 1-z/8 by grind)
  unfold bend; grind

theorem chosen_bounds (h : Z ≤ K) (hv : 0<v) (hv' : v ≤ 1/2) :
    let x := zed K Z
    let y := chosen K Z v
    1 ≤ bend x ∧ bend x ≤ 2 ∧ bend x ≤ y ∧ y*v ≤ bend x/2 ∧
      y*(1-x*(1-2*v))=bend x ∧ 0 < 1-x*(1-2*v) := by
  let x := zed K Z
  have hr : Ratio Z (2*K-Z) x := ratio (by omega)
  have hx := hr.nn
  have hy := hr.le
  have hp := rat_mul_nonneg hx (show 0 ≤ 1-2*v by grind)
  have hq := rat_mul_le_mul_of_nonneg_right hy (show 0 ≤ 1-2*v by grind)
  have hl : 0 < 1-x*(1-2*v) := by grind
  have ho : chosen K Z v * (1-x*(1-2*v))=bend x :=
    rat_div_mul_cancel (Rat.ne_of_gt hl)
  have hn := chosen_ge h hv hv'
  have ha := Rat.mul_nonneg (Rat.le_of_lt (show 0 < chosen K Z v by grind)) hp
  have hb := Rat.mul_le_mul_of_nonneg_left hq (show 0 ≤ chosen K Z v by grind)
  have he := bend_bounds hx hy
  exact ⟨he.1,he.2,by grind,by grind,ho,hl⟩

theorem cast_diff {a b : Nat} (h : b ≤ a) : ((a-b:Nat):Rat) = (a:Rat)-b := by
  have hx := congrArg (fun n : Nat => (n:Rat)) (Nat.sub_add_cancel h)
  rw [Rat.natCast_add] at hx; grind

theorem cancel_lt {a b c : Rat} (h : 0<c) (he : a*c=b*c) : a=b := by
  have := Rat.mul_inv_cancel c (Rat.ne_of_gt h)
  grind

theorem zed_eq (h : Z ≤ K) :
    (2*(K:Rat)-Z)*zed K Z=Z := by
  have hc : Ratio Z (2*K-Z) (zed K Z) := ratio (by omega)
  have he := hc.eq
  rw [cast_diff (by omega), Rat.natCast_mul,Rat.natCast_ofNat] at he
  exact he

theorem shape_eq (h : Z ≤ K) :
    shape (zed K Z) = fraction Z K * (2-fraction Z K) := by
  let z := zed K Z
  let f := fraction Z K
  have hc : Ratio Z (2*K-Z) z := ratio (by omega)
  have hp := hc.nn
  have ht : 0<1+z := by grind
  have hr : f * (1+z) = 2*z := by
    by_cases hK : K=0
    · subst K; have he : Z=0 := by omega
      subst Z; exact (by decide +kernel : fraction 0 0 * (1+zed 0 0) = 2*zed 0 0)
    have he := zed_eq h
    have eq : (K:Rat)*f = Z := (ratio h).eq
    have hf : (K:Rat) ≠ 0 := Rat.ne_of_gt (rat_natCast_pos (by omega))
    apply cancel_lt (rat_natCast_pos (show 0<K by omega))
    grind
  apply cancel_lt (rat_pow_pos ht 2)
  unfold shape
  rw [rat_div_mul_cancel (Rat.ne_of_gt (rat_pow_pos ht 2))]
  grind

theorem linear_part (h : Z ≤ K) (he : R*(1-zed K Z*(1-2*v))=bend (zed K Z)) :
    ((K:Rat)-Z)*(R-1)+Z*(R*v-1) = (Z:Rat)*(1-zed K Z)/16 := by
  have hz := zed_eq h
  unfold bend at he
  have hr := congrArg (fun a => (2*(K:Rat)-Z)*a) he
  grind

theorem quadratic_left {x y r : Rat} (hy : 1 ≤ y) (hy' : y ≤ 2)
    (he : y ≤ x) (hx : 1 ≤ r) (hr : r ≤ x) :
    (y-1)^2/4 ≤ (x-1)^2/(2*r) := by
  have hu : 0 < 2*r := by grind
  have ha := rat_mul_nonneg (show 0≤x-y by grind)
    (show 0 ≤ x*y-1 by
      have := rat_mul_nonneg (show 0≤x-1 by grind) (show 0≤y-1 by grind); grind)
  have hb := rat_mul_le_mul_of_nonneg_right hr (square_nn (y-1))
  have hd := rat_mul_le_mul_of_nonneg_right hy' (square_nn (x-1))
  apply (rat_le_div_iff hu).mpr; grind

theorem quadratic_right {x y : Rat} (hy : y ≤ 2) (hx : x ≤ y/2) :
    (2-y)^2/8 ≤ (1-x)^2/2 := by
  have := rat_mul_nonneg (show 0 ≤ y/2-x by grind) (show 0 ≤ 2-x-y/2 by grind)
  grind

theorem quadratic_part (h : Z ≤ K) (hu : 0≤u) (hu' : u≤1)
    (hr : 1≤R) (h₁ : 1≤bend (zed K Z)) (h₂ : bend (zed K Z)≤2)
    (h₃ : bend (zed K Z)≤R) (h₄ : R*v≤bend (zed K Z)/2) :
    (Z:Rat)*(1-zed K Z)/8 ≤ ((K:Rat)-Z)*((R-1)^2/(2*linear u R))+
      Z*((1-R*v)^2/2) := by
  let b := bend (zed K Z)
  have hl := linear_big hu hr
  have hf := rat_mul_le_mul_of_nonneg_right hu' (show 0 ≤ R-1 by grind)
  have hd : linear u R ≤ R := by unfold linear;grind
  have hp := Rat.natCast_le_natCast.mpr h
  have ha := Rat.mul_le_mul_of_nonneg_left (quadratic_left h₁ h₂ h₃ hl hd)
    (show 0≤(K:Rat)-Z by grind)
  have hb := Rat.mul_le_mul_of_nonneg_left (quadratic_right h₂ h₄) (rat_natCast_nonneg Z)
  have hx := zed_eq h
  have ht := rat_mul_nonneg (show 0 ≤ 2*(K:Rat)-Z by have := rat_natCast_nonneg Z;grind)
    (square_nn (b-1-zed K Z))
  have hw : ((K:Rat)-Z)*((b-1)^2/4)+Z*((2-b)^2/8) =
      (Z:Rat)*(1-zed K Z)/8 + (2*(K:Rat)-Z)*(b-1-zed K Z)^2/8 := by grind
  grind

end VariableTree.Analysis
