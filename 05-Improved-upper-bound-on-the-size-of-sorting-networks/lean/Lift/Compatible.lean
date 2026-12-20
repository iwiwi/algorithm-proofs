module

public import Lift.Reverse

/-! # Simultaneous agreement on every individually reversible edge -/
@[expose] public section
namespace VariableTree
open DarbouxLog SubQuadraticSort SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb

namespace Profiles

variable {k : Nat}

/-- A mixed low edge permits a swap precisely when both upper
endpoints are one. Equivalently its zero endpoint is a hole. -/
def lowMask (π : Shuffle (2*k)) (x y : Word (2*k)) (i : Fin k) : Bool :=
  mixed (x ∘ π) i && leftHalf (y ∘ π) i

/-- At a mixed high edge both lower endpoints must be zero. -/
def highMask (σ : Shuffle (2*k)) (x y : Word (2*k)) (i : Fin k) : Bool :=
  mixed (y ∘ σ) i && !rightHalf (x ∘ σ) i

theorem other_bit {a b p : Bool} (hm : (a != b) = true) (h : a ≠ p) : b=p := by
  revert hm h
  cases a <;> cases b <;> cases p <;> decide

theorem low_pref {π : Shuffle (2*k)} (hp : π ∈ perms (2*k))
    {x y : Word (2*k)} (h : Under x y) (p : Word k)
    (hs : ∀ z, Under z y → Same π x z → score π z p ≤ score π x p) :
    Agrees (lowMask π x y) (first (x ∘ π)) p := by
  intro i hi
  rw [lowMask,lo_eq,Bool.and_eq_true,Bool.and_eq_true] at hi
  exact Classical.byContradiction fun hn => by
    have ha : Allowed π (zeroWord _) x y i :=
      ⟨by simp [first,zeroWord],fun _ => hi.2.1,by simp [second,zeroWord],fun _ => hi.2.2⟩
    obtain ⟨z,hz,he,hgt⟩ := reverse_pair hp ⟨bottom x,h⟩ i ha p hn (other_bit hi.1 hn)
    exact Nat.not_le.mpr hgt (hs z hz.2 he)

theorem high_pref {σ : Shuffle (2*k)} (hp : σ ∈ perms (2*k))
    {x y : Word (2*k)} (h : Under x y) (p : Word k)
    (hs : ∀ z, Under x z → Same σ y z → score σ z p ≤ score σ y p) :
    Agrees (highMask σ x y) (first (y ∘ σ)) p := by
  intro i hi
  rw [highMask,hi_eq,Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_false_iff] at hi
  exact Classical.byContradiction fun hn => by
    have ha : Allowed σ x y (fullWord _) i :=
      ⟨by simp [hi.2.1],by simp [first,fullWord],by simp [hi.2.2],by simp [second,fullWord]⟩
    obtain ⟨z,hz,he,hgt⟩ := reverse_pair hp ⟨h,topmost y⟩ i ha p hn (other_bit hi.1 hn)
    exact Nat.not_le.mpr hgt (hs z hz.1 he)

/-- With the four outputs fixed, maximize the total number of
agreements with the two sets of preferred orders. -/
theorem compatible {π σ : Shuffle (2*k)} (hp : π ∈ perms (2*k)) (hq : σ ∈ perms (2*k))
    {a b : Word (2*k)} (ho : Under a b) (p q : Word k) :
    ∃ x y, Under x y ∧ Same π a x ∧ Same σ b y ∧
      Agrees (lowMask π x y) (first (x ∘ π)) p ∧
      Agrees (highMask σ x y) (first (y ∘ σ)) q := by
  let P := fun s : Word (2*k) × Word (2*k) =>
    Under s.1 s.2 ∧ Same π a s.1 ∧ Same σ b s.2
  let F := fun s : Word (2*k) × Word (2*k) => score π s.1 p + score σ s.2 q
  obtain ⟨⟨x,y⟩,⟨h,hx,hy⟩,hs⟩ := max_exists (P:=P) F (k+k)
    ⟨(a,b),ho,Same.refl _ _,Same.refl _ _⟩
    (fun _ => Nat.add_le_add (score_le _ _ _) (score_le _ _ _))
  refine ⟨x,y,h,hx,hy,low_pref hp h p ?_,high_pref hq h q ?_⟩
  · intro z hz he
    exact Nat.le_of_add_le_add_right (hs (z,y) ⟨hz,hx.trans he,hy⟩)
  · intro z hz he
    exact Nat.le_of_add_le_add_left (hs (x,z) ⟨hz,hx,hy.trans he⟩)

end Profiles
end VariableTree
