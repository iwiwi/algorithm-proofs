module

public import Lift.Impact

/-! # Logarithmic charges for the two actual panels -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

variable {d m j Z : Nat}

def rawLo (d m : Nat) (Z : Nat) : {j : Nat} → DataAt j → Rat
  | 0, _ => 1
  | j+1,.fork p q =>
    let n := width (d+j) m
    let k := load p+load q
    let K := 2*n-k
    let v := lowV d m p
    dual K (k-2*load p) Z (n+load p-k) v (lowW d m p q) (chosen K Z v)

def rawHi (d m : Nat) (Z : Nat) : {j : Nat} → DataAt j → Rat
  | 0, _ => 1
  | _+1,.fork p q =>
    let k := load p+load q
    let v := highV d m q
    dual k (k-2*load p) Z (load p) v (highW d m p q) (chosen k Z v)

noncomputable def lowCost (M : Nat) (z : Rat) (x : Stat) :=
  debit z x.mixed (lTerm M x) (rTerm x)

noncomputable def highCost (M : Nat) (z : Rat) (x : Stat) :=
  debit z x.mixed (rTerm x) (lTerm M x)

theorem slack_nn {K Z : Nat} (hz : Z≤K) :
    0 ≤ ofRat ((Z:Rat)*(1-zed K Z)/128) := by
  have hr : Ratio Z (2*K-Z) (zed K Z) := ratio (by omega)
  have ht := hr.le
  have := rat_mul_nonneg (rat_natCast_nonneg Z) (show 0≤1-zed K Z by grind)
  exact embed_nn (by grind)

theorem debit_leaf (z : Rat) (M a : Nat) :
    lowCost M z (stat (.leaf a)) = 0 ∧ highCost M z (stat (.leaf a)) = 0 := by
  have he : ∀ k, impact k 0 0 = 0 := fun k => Rat.zero_mul _
  simp only [lowCost,highCost,debit,lTerm,rTerm,stat,he,Rat.mul_zero,Rat.add_zero,
    Rat.natCast_ofNat, embed_zero]
  grind

theorem low_cost {p : DataAt j} (hp : feasible d m p) (hz : Z ≤ width (d+j) m - load p) :
    let z := zed (width (d+j) m - load p) Z
    0 < rawLo d m Z p ∧ ln (rawLo d m Z p) + lowCost (width (d+j) m) z (stat p)
      ≤ ofRat ((Z:Rat)*(1-z)/128) := by
  cases p with
  | leaf a =>
    dsimp only [rawLo]
    rw [ln_one,(debit_leaf _ _ _).1,QReal.zero_add]
    exact ⟨by decide,slack_nn hz⟩
  | @fork j p q =>
    have hk := hp.2.2
    have hi := left_impact hp
    obtain ⟨hv,hv',_,hw'⟩ := low_range hp.1 hp.2.1
    have hw : 0<lowW d m p q := by
      have hl := (zGain_range hp.2.1 _ (Nat.sub_le _ (load p))).1
      unfold lowW; grind
    have ht := tilt_debit (l:=width (d+j) m+load p-(load p+load q)) hz hk.z hv hv' hw hw' rfl
    rw [hi.1,hi.2] at ht
    dsimp only [lowCost]
    rw [show (stat (.fork p q)).mixed=load p+load q-2*load p by
      simp only [stat,Stat.join,ones_eq]; omega]
    exact ht

theorem high_cost {p : DataAt j} (hp : feasible d m p) (hz : Z ≤ load p) :
    let z := zed (load p) Z
    0 < rawHi d m Z p ∧ ln (rawHi d m Z p) + highCost (width (d+j) m) z (stat p)
      ≤ ofRat ((Z:Rat)*(1-z)/128) := by
  cases p with
  | leaf a =>
    dsimp only [rawHi]
    rw [ln_one,(debit_leaf _ _ _).2,QReal.zero_add]
    exact ⟨by decide,slack_nn hz⟩
  | @fork j p q =>
    have hi := right_impact hp
    obtain ⟨hv,hv',_,hw'⟩ := high_range hp.1 hp.2.1
    have hw : 0<highW d m p q := by
      have hl := (oGain_range hp.1 _ (Nat.sub_le_sub_right (feasible_bound hp.2.1) (load p))).1
      unfold highW; grind
    have ht := tilt_debit (l:=load p) hz (Nat.sub_le (load p+load q) (2*load p)) hv hv' hw hw' rfl
    rw [hi.1,hi.2] at ht
    dsimp only [highCost]
    rw [show (stat (.fork p q)).mixed=load p+load q-2*load p by
      simp only [stat,Stat.join,ones_eq]; omega]
    exact ht

end VariableTree.Analysis
