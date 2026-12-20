module

public import Lift.Side

/-! # Separating the local expectations -/
@[expose] public section
namespace VariableTree
open DarbouxLog SubQuadraticSort SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb

namespace Profiles

namespace Sampling


variable {d m j n : Nat}

theorem front_product (f g : Top d m j → Rat) :
    frontExp (fun U => frontExp (fun V => f U * g V)) = frontExp f * frontExp g := by
  simp only [front_smul]
  conv => lhs; arg 1; ext; rw [Rat.mul_comm]
  rw [front_smul,Rat.mul_comm]

theorem separate_two (f g : Top d m j → Rat) (c : Rat)
    (h : Top d m j → Top d m j → Rat)
    (he : ∀ U V, h U V = c*(f U * g V)) :
    frontExp (fun U => frontExp (h U)) = c*(frontExp f * frontExp g) := by
  rw [← front_product,← front_smul]
  congr 1; funext U; rw [← front_smul,funext (he U)]

theorem front_fork (f : Top d m (j+1) → Rat) :
    frontExp f =
      mean (fun π => frontExp (fun U => frontExp (fun V => f (.fork π U V)))) := rfl

noncomputable def leftPart (d m : Nat) (p q : DataAt j)
    (x y : Word (2*width (d+j) m)) : Top d m (j+1) → Rat
  | .fork π U V => ind (counts (.fork π U V) x = .fork p q) * shareLow π U V x y

noncomputable def rightPart (d m : Nat) (p q : DataAt j)
    (x y : Word (2*width (d+j) m)) : Top d m (j+1) → Rat
  | .fork π U V => ind (counts (.fork π U V) y = .fork p q) * shareHigh π U V x y

theorem rearrange (x y u v w : Rat) : x*y*(u*(v*w)) = u*(x*v*(y*w)) := by grind

theorem left_integral (p q : DataAt j) (x y : Word (2*width (d+j) m)) :
    frontExp (leftPart d m p q x y) = mean (below d m p q x y) := by
  rw [front_fork]
  apply mean_eq
  intro π _
  dsimp only [below,endpoint]
  apply separate_two
  intro U V
  rw [leftPart]
  erw [counts_fork,ind_fork]
  simp only [shareLow,SafeLow,ind_and]
  exact rearrange _ _ _ _ _

theorem right_integral (p q : DataAt j) (x y : Word (2*width (d+j) m)) :
    frontExp (rightPart d m p q x y) = mean (above d m p q x y) := by
  rw [front_fork]
  apply mean_eq
  intro π _
  dsimp only [above,endpoint]
  apply separate_two
  intro U V
  rw [rightPart]
  erw [counts_fork,ind_fork]
  simp only [shareHigh,SafeHigh,ind_and]
  exact rearrange _ _ _ _ _

/-- A prescribed local profile starting at a single word. -/
noncomputable def priced (d m : Nat) (p : DataAt j) (x : Word (width (d+j) m)) : Rat :=
  frontExp (fun T : Top d m j => ind (counts T x=p) * mass T x)

noncomputable def run (d m : Nat) (a b c e : DataAt j)
    (x : Word (2*(2*width (d+j) m))) (θ : Shuffle (2*(2*width (d+j) m))) :=
  let l := leftHalf (x ∘ θ)
  let r := rightHalf (x ∘ θ)
  discount (mixed (x ∘ θ)) * (mean (below d m a b l r) * mean (above d m c e l r))

theorem separate (a b c e : DataAt j) (x : Word (2*(2*width (d+j) m))) :
    priced d m (.fork (.fork a b) (.fork c e)) x = mean (run d m a b c e x) := by
  erw [priced,front_fork]
  apply mean_eq
  intro θ _
  dsimp only [run]
  erw [← left_integral,← right_integral]
  apply separate_two
  intro X Y
  cases X with
  | fork π U V =>
    cases Y with
    | fork σ W Z =>
      erw [counts_fork,ind_fork]
      simp only [leftPart,rightPart,mass]
      exact rearrange _ _ _ _ _

theorem below_nn (p q : DataAt j) (x y : Word (2*width (d+j) m)) :
    0 ≤ mean (below d m p q x y) :=
  mean_nn fun _ => rat_mul_nonneg (discount_nn _)
    (rat_mul_nonneg (endpoint_nn _ _ _ _) (endpoint_nn _ _ _ _))

theorem above_nn (p q : DataAt j) (x y : Word (2*width (d+j) m)) :
    0 ≤ mean (above d m p q x y) :=
  mean_nn fun _ => rat_mul_nonneg (discount_nn _)
    (rat_mul_nonneg (endpoint_nn _ _ _ _) (endpoint_nn _ _ _ _))



theorem front_const_zero (j : Nat) : frontExp (fun _ : Top d m j => (0:Rat))=0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [frontExp]
    simp only [ih,sumListRat_const,Rat.mul_zero,Rat.div_def,Rat.zero_mul]

theorem front_zero {f : Top d m j → Rat} (hf : ∀ T, ValidTop T → f T = 0) : frontExp f = 0 := by
  have hl : frontExp f ≤ frontExp (fun _ : Top d m j => 0) :=
    front_mono fun T hv => by rw [hf _ hv]; exact Rat.le_refl
  have hr : frontExp (fun _ : Top d m j => 0) ≤ frontExp f :=
    front_mono fun T hv => by rw [hf _ hv]; exact Rat.le_refl
  exact (Rat.le_antisymm hl hr).trans (front_const_zero _)

theorem below_zero (p q : DataAt j) (x y : Word (2*width (d+j) m))
    (h : weight x ≠ load p+load q) : mean (below d m p q x y) = 0 := by
  rw [← left_integral]
  apply front_zero
  intro U hv
  have he : counts U x ≠ .fork p q :=
    fun hc => h ((feasible_count hv x).2.symm.trans (congrArg load hc))
  cases U; rw [leftPart,ind_not he,Rat.zero_mul]

theorem above_zero (p q : DataAt j) (x y : Word (2*width (d+j) m))
    (h : weight y ≠ load p+load q) : mean (above d m p q x y) = 0 := by
  rw [← right_integral]
  apply front_zero
  intro U hv
  have he : counts U y ≠ .fork p q :=
    fun hc => h ((feasible_count hv y).2.symm.trans (congrArg load hc))
  cases U; rw [rightPart,ind_not he,Rat.zero_mul]

theorem priced_zero {p : DataAt j} (x : Word (width (d+j) m))
    (h : ¬(feasible d m p ∧ weight x=load p)) : priced d m p x=0 := by
  apply front_zero
  intro T hv
  have he : counts T x ≠ p := by
    intro he
    have := feasible_count hv x
    rw [he] at this
    exact h ⟨this.1,this.2.symm⟩
  rw [ind_not he,Rat.zero_mul]

end Sampling
end Profiles
end VariableTree
