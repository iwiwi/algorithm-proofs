module

public import Lift.Second

/-! # Bounds at a grandchild and on missing levels -/
@[expose] public section
namespace VariableTree
open DarbouxLog SubQuadraticSort SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb

namespace Profiles

namespace Sampling


variable {d m j : Nat}

def feasible (d m : Nat) : {j : Nat} → DataAt j → Prop
  | 0, .leaf k => k ≤ width d m
  | j+1, .fork p q =>
      feasible d m p ∧ feasible d m q ∧ Legal (width (d+j) m) (load p+load q) (load p)

theorem feasible_count {T : Top d m j} (hv : ValidTop T) (x : Word (width (d+j) m)) :
    feasible d m (counts T x) ∧ load (counts T x) = weight x := by
  induction T with
  | base => exact ⟨weight_le _ _,rfl⟩
  | @fork j π U V ih₀ ih₁ =>
    obtain ⟨h,h₀,h₁⟩ := hv
    obtain ⟨hp,hu⟩ := ih₀ h₀ (leftHalf (x ∘ π))
    obtain ⟨hq,hv⟩ := ih₁ h₁ (rightHalf (x ∘ π))
    rw [counts_fork,feasible,load,hu,hv,weight_leftHalf_add_rightHalf]
    have hs := weight_leftHalf_bounds (x ∘ π)
    exact ⟨⟨hp,hq,hs.1,hs.2⟩,weight_comp_perm h x⟩

theorem feasible_bound {p : DataAt j} (hp : feasible d m p) :
    load p ≤ width (d+j) m := by
  induction p with
  | leaf => exact hp
  | @fork j a b ha hb =>
    rw [load]
    have := ha hp.1
    have := hb hp.2.1
    change _ ≤ 2*width (d+j) m
    omega

/-- The cost at a grandchild. Height zero means no comparison. -/
def paid (d m : Nat) : {j : Nat} → DataAt j → Rat
  | 0, _ => 1
  | j+1, .fork p q => ordinary (width (d+j) m) (load p+load q) (load p)

theorem paid_nn (d m : Nat) (p : DataAt j) : 0 ≤ paid d m p := by
  cases p with
  | leaf => rw [paid]; decide
  | fork p q => exact ordinary_nn _ _ _

def zGain (d m : Nat) : {j : Nat} → DataAt j → Nat → Rat
  | 0, _, _ => 1
  | j+1, .fork p q, b => zeroGain (width (d+j) m) (load p+load q) (load p) b

def oGain (d m : Nat) : {j : Nat} → DataAt j → Nat → Rat
  | 0, _, _ => 1
  | j+1, .fork p q, a => oneGain (width (d+j) m) (load p+load q) (load p) a

theorem zGain_range {p : DataAt j} (hp : feasible d m p) (b : Nat) (hb : b ≤ load p) :
    1/2 ≤ zGain d m p b ∧ zGain d m p b ≤ 1 := by
  cases p with
  | leaf => rw [zGain]; decide +kernel
  | fork p q => exact zero_gain hp.2.2 b hb

theorem oGain_range {p : DataAt j} (hp : feasible d m p) (a : Nat)
    (ha : a ≤ width (d+j) m - load p) :
    1/2 ≤ oGain d m p a ∧ oGain d m p a ≤ 1 := by
  cases p with
  | leaf => rw [oGain]; decide +kernel
  | fork p q => exact one_gain hp.2.2 a ha

noncomputable def endpoint (d m : Nat) (p : DataAt j)
    (lo x hi : Word (width (d+j) m)) : Rat :=
  frontExp (fun U : Top d m j => ind (counts U x=p) * ind (locked U lo x hi))

theorem endpoint_nn (p : DataAt j) (lo x hi : Word (width (d+j) m)) :
    0 ≤ endpoint d m p lo x hi := front_nn _ (fun _ => rat_mul_nonneg (ind_nn _) (ind_nn _))

theorem endpoint_zero (p : DataAt j) (lo x hi : Word (width (d+j) m)) (he : weight x ≠ load p) :
    endpoint d m p lo x hi = 0 := by
  have hz : ∀ T : Top d m j, ValidTop T → counts T x ≠ p :=
    fun T hv heq => he ((feasible_count hv x).2.symm.trans (congrArg load heq))
  have h : frontExp (fun _ : Top d m j => (0:Rat)) = 0 := by
    clear hz he p lo x hi
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [frontExp]; simp only [ih,sumListRat_const,Rat.mul_zero,Rat.div_def,Rat.zero_mul]
  have hle : endpoint d m p lo x hi ≤ frontExp (fun _ : Top d m j => (0:Rat)) := by
    apply front_mono
    intro T hv; rw [ind_not (hz T hv),Rat.zero_mul]; exact Rat.le_refl
  rw [h] at hle
  exact Rat.le_antisymm hle (endpoint_nn _ _ _ _)

theorem endpoint_leaf (k : Nat) (lo x hi : Word (width d m)) (he : weight x=k) :
    endpoint d m (.leaf k) lo x hi=1 := by
  change ind (Panel.leaf (weight x)=Panel.leaf k) * ind True = 1
  rw [he,ind_of rfl,ind_of trivial,Rat.one_mul]

theorem endpoint_fork (k i : Nat) (lo x hi : Word (width (d+1) m)) :
    endpoint d m (.fork (.leaf i) (.leaf k)) lo x hi = finalCost lo x hi i k := by
  unfold endpoint
  rw [frontExp]
  unfold finalCost mean
  congr 1
  apply sumListRat_congr
  intro π _
  simp only [frontExp,counts_fork,counts_base,Panel.fork.injEq,Panel.leaf.injEq,locked]; rfl

theorem endpoint_low {p : DataAt j} (hp : feasible d m p) (hj : j ≤ 1)
    (lo x hi : Word (width (d+j) m)) (he : weight x=load p) :
    endpoint d m p lo x hi ≤ paid d m p * (zGain d m p (sources lo x))^(targets x hi) := by
  match j,p with
  | 0,.leaf k =>
    rw [endpoint_leaf (d:=d) k lo x hi he,zGain,paid,one_power,Rat.one_mul]; exact Rat.le_refl
  | 1,.fork (.leaf i) (.leaf k) =>
    rw [endpoint_fork]; exact final_for_zeros lo x hi he hp.2.2

theorem endpoint_high {p : DataAt j} (hp : feasible d m p) (hj : j ≤ 1)
    (lo x hi : Word (width (d+j) m)) (he : weight x=load p) :
    endpoint d m p lo x hi ≤ paid d m p * (oGain d m p (targets x hi))^(sources lo x) := by
  match j,p with
  | 0,.leaf k =>
    rw [endpoint_leaf (d:=d) k lo x hi he,oGain,paid,one_power,Rat.one_mul]; exact Rat.le_refl
  | 1,.fork (.leaf i) (.leaf k) =>
    rw [endpoint_fork]; exact final_for_ones lo x hi he hp.2.2

end Sampling
end Profiles
end VariableTree
