module

public import Lift.Representative

/-! # A weighted bound for all images through three layers -/
@[expose] public section
namespace VariableTree
open DarbouxLog SubQuadraticSort SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb

namespace Profiles

variable {d m j : Nat}

/-- The weight of a preimage is zero if any of the four
third-layer restrictions fails. For a tree of height two they are
empty. The two weights below the root otherwise depend on separate
random permutations when the child words have been fixed. -/
noncomputable def shareLow (π : Shuffle (2*width (d+j) m)) (U V : Top d m j)
    (x y : Word (2*width (d+j) m)) :=
  discount (lowMask π x y) * ind (SafeLow π U V x y)
noncomputable def shareHigh (π : Shuffle (2*width (d+j) m)) (U V : Top d m j)
    (x y : Word (2*width (d+j) m)) :=
  discount (highMask π x y) * ind (SafeHigh π U V x y)

noncomputable def mass : {j : Nat} → Top d m j → Word (width (d+j) m) → Rat
  | 0, _, _ => 1
  | 1, .fork θ _ _, x => discount (mixed (x ∘ θ))
  | _+2, .fork θ (.fork π U V) (.fork σ W Z), x =>
    let a := leftHalf (x ∘ θ)
    let b := rightHalf (x ∘ θ)
    discount (mixed (x ∘ θ)) * (shareLow π U V a b * shareHigh σ W Z a b)

theorem mass_base (T : Top d m 0) : Covers (allWords _) (outcome T) (mass T) := by
  intro x
  apply Rat.le_trans _ (sum_single _ (mem_allWords x)
    (fun _ => rat_mul_nonneg (ind_nn _) (show 0 ≤ (1:Rat) by decide)))
  rw [ind_of rfl]; decide +kernel

theorem mass_one {θ : Shuffle (width (d+1) m)} (hθ : θ ∈ perms (width (d+1) m)) :
    Covers (allWords _) (outcome (.fork (d:=d) (m:=m) (j:=0) θ (.base : Top d m 0) .base))
      (mass (.fork (d:=d) (m:=m) (j:=0) θ .base .base)) := by
  let T := (Top.fork (d:=d) (m:=m) (j:=0) θ (.base : Top d m 0) .base)
  have h : Covers (allWords _) (outcome T)
      (fun x => discount (mixed (x ∘ θ))*1) := by
    apply average _ (fun x => first (x ∘ θ))
    intro p x
    obtain ⟨y,ha,hb,hy⟩ := lift_order (n:=width d m) hθ (ordered (x ∘ θ)) p
    have he : outcome T y=outcome T x := equal_out _ _ ⟨ha,hb⟩
    apply Rat.le_trans _ (sum_single _ (mem_allWords y)
      (fun _ => rat_mul_nonneg (ind_nn _) (rat_mul_nonneg (ind_nn _) (by decide))))
    erw [ind_of he,ind_of hy]; decide +kernel
  exact h.change (fun x => Rat.mul_one _)

theorem mass_two {θ : Shuffle (2*(2*width (d+j) m))}
    {π σ : Shuffle (2*width (d+j) m)} {U V W Z : Top d m j}
    (hθ : θ ∈ perms _) (hp : ValidTop (.fork π U V)) (hq : ValidTop (.fork σ W Z)) :
    Covers (allWords _) (outcome (.fork (d:=d) (m:=m) (j:=j+1) θ (.fork π U V) (.fork σ W Z)))
      (mass (.fork (d:=d) (m:=m) (j:=j+1) θ (.fork π U V) (.fork σ W Z))) := by
  let T := Top.fork (d:=d) (m:=m) (j:=j+1) θ (.fork π U V) (.fork σ W Z)
  let a (x : Word (2*(2*width (d+j) m))) := leftHalf (x ∘ θ)
  let b (x : Word (2*(2*width (d+j) m))) := rightHalf (x ∘ θ)
  have ht := three_preferences (out:=outcome T)
    (fun x => mixed (x ∘ θ)) (fun x => first (x ∘ θ))
    (fun x => lowMask π (a x) (b x)) (fun x => first (a x ∘ π))
    (fun x => highMask σ (a x) (b x)) (fun x => first (b x ∘ σ))
    (fun x => SafeLow π U V (a x) (b x) ∧ SafeHigh σ W Z (a x) (b x))
  apply Covers.change (f:=_) (ht ?_)
  · intro x
    change _ = discount (mixed (x ∘ θ)) * (shareLow π U V (a x) (b x) * shareHigh σ W Z (a x) (b x))
    simp only [shareLow,shareHigh,ind_and]
    grind
  · intro x p q r
    obtain ⟨u,v,h,hu,hv,hl,hr,h₀,h₁⟩ := representative hp hq (ordered (x ∘ θ)) q r
    obtain ⟨y,hy,hz,hp'⟩ := lift_order hθ h p
    refine ⟨y,?_,hp',?_⟩
    · have he : outcome (.fork π U V) (a y) = outcome (.fork π U V) (a x) := by
        unfold a; rw [hy]; exact hu
      have hf : outcome (.fork σ W Z) (b y) = outcome (.fork σ W Z) (b x) := by
        unfold b; rw [hz]; exact hv
      exact Panel.fork.injEq _ _ _ _ |>.mpr ⟨he,hf⟩
    · unfold a b; rw [hy,hz]; exact ⟨hl,hr,h₀,h₁⟩

theorem mass_cover (T : Top d m j) (hv : ValidTop T) :
    Covers (allWords _) (outcome T) (mass T) := by
  match j, T with
  | 0, _ => exact mass_base _
  | 1, .fork _ .base .base => exact mass_one (d:=d) (m:=m) hv.1
  | _+2, .fork _ (.fork _ _ _) (.fork _ _ _) =>
    exact mass_two hv.1 hv.2.1 hv.2.2

noncomputable def discounted : Bound := fun d m {_} q => weighted (d:=d) (m:=m) q mass

/-- The restriction used in the sampling argument bounds the
expected number of distinct output frontiers of each given type. -/
theorem discounted_majorant : Majorant discounted := by
  intro d m j _ q _
  exact images_le (d:=d) (m:=m) q mass_cover

open ReserveLiftRate

theorem upper_of_discounted (h : LocalPrices discounted R0) :
    ∃ C : Nat, ∀ n : Nat, 1 ≤ n → ∃ net : List (Nat × Nat),
      IsSortingNet n net ∧
      ∀ m : Nat, n ≤ 2^m → 100*net.length ≤ 667*n*m + C*n :=
  upper_of_criterion (criterion_of_local discounted_majorant h)

end Profiles
end VariableTree
