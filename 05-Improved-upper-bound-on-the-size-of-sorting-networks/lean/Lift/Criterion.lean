module

public import Lift.Simultaneous
public import Lift.Theorem

/-! # Reduction to a finite inequality on profiles -/
@[expose] public section
namespace VariableTree
open DarbouxLog SubQuadraticSort SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb

namespace Profiles

open ReserveLiftRate

/-- Prices of panels. The input to the function contains just the counts
at the leaves, without any observations of the permutations. -/
abbrev Prices := {d : Nat} → History → DataAt d → Nat

variable {D m R d : Nat}

def PanelBounds (R m : Nat) (p : DataAt d) (a : Nat) : Prop :=
  min (load p) (width d m - load p) * scale R ≤ 2^43*a ∧ a ≤ 9*scale R*width d m

def Pays (m : Nat) (h : History) (d : Nat) (a b c : Nat) : Prop :=
  h.rate*b + h.reflect.rate*c ≤ (a:Rat) + 16*(2*(width d m:Rat))

structure Sufficient (R D m : Nat) (A : Prices) : Prop where
  bounds : ∀ {d : Nat}, d ≤ D → ∀ p ∈ panels m d, ∀ h, PanelBounds R m p (A h p)
  step : ∀ {d : Nat}, d+1 ≤ D → ∀ p ∈ panels m d, ∀ q ∈ panels m d,
    Large D m (.fork p q) →
      ∀ h, Pays m h d (A h (.fork p q)) (A h.lower p) (A h.upper q)

theorem on_word {A : Prices} (ha : Sufficient R D m A) (hd : d ≤ D)
    (T : Tree d m) (hv : ValidTree T) (x : Word (width d m)) (h : History) :
    Admissible R x (A h (read T x)) := by
  have he := ha.bounds hd _ (read_mem T x) h
  unfold PanelBounds at he
  rw [load_read T hv] at he
  exact he

theorem witness {A : Prices} (ha : Sufficient R D m A) (hd : d ≤ D)
    (T : Tree d m) (hv : ValidTree T) (hg : Good D T)
    (x : Word (width d m)) (h : History) : Witness R T h x (A h (read T x)) := by
  have hw := on_word ha hd T hv x h
  induction T generalizing h with
  | leaf => exact .leaf hw
  | @node d m π S T ih₀ ih₁ =>
    have hd' : d ≤ D := by omega
    have hl := ih₀ ha hd' hv.2.1 hg.2.1 (leftHalf (x ∘ π)) h.lower
      (on_word ha hd' S hv.2.1 _ _)
    have hr := ih₁ ha hd' hv.2.2 hg.2.2 (rightHalf (x ∘ π)) h.upper
      (on_word ha hd' T hv.2.2 _ _)
    exact .node hw hl hr (ha.step hd _ (read_mem S _) _ (read_mem T _) (hg.1 x) h)

def Criterion (R : Nat) : Prop := ∃ A : Prices, Sufficient R (32*R) (2^(6*R)) A

theorem tree_of_criterion (hc : Criterion R) : Condition R := by
  obtain ⟨A,ha⟩ := hc
  obtain ⟨T,hv,hg⟩ := simultaneous (32*R) (2^(6*R))
  exact ⟨T,hv,fun x => ⟨_,witness ha (Nat.le_refl _) T hv hg x .middle⟩⟩

theorem upper_of_criterion (h : Criterion R0) :
    ∃ C : Nat, ∀ n : Nat, 1 ≤ n → ∃ net : List (Nat × Nat),
      IsSortingNet n net ∧
      ∀ m : Nat, n ≤ 2^m → 100*net.length ≤ 667*n*m + C*n :=
  upper_of_tree (tree_of_criterion h)

end Profiles
end VariableTree
