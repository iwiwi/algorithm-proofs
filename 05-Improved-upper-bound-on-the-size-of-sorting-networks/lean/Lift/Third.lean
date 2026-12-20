module

public import Lift.Capacity

/-! # Reversals in the next two levels -/
@[expose] public section
namespace VariableTree
open DarbouxLog SubQuadraticSort SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb

namespace Profiles

variable {d m j : Nat}

/-- Count first bits equal to one. Once both exit words have been
fixed, this differs from the number of 10 pairs by a constant. -/
def rises : {j : Nat} → Top d m j → Word (width (d+j) m) → Nat
  | 0, _, _ => 0
  | _+1, .fork π _ _, x => rise π x

def locked : {j : Nat} → Top d m j → Word (width (d+j) m) → Word (width (d+j) m) →
    Word (width (d+j) m) → Prop
  | 0, _, _, _, _ => True
  | _+1, .fork π _ _, lo, x, hi => Blocked π lo x hi

theorem rises_le (T : Top d m j) (x : Word (width (d+j) m)) : rises T x ≤ width (d+j) m := by
  cases T with
  | base => exact Nat.zero_le _
  | @fork j π S T =>
    have hs := score_le π x (fullWord (width (d+j) m))
    exact Nat.le_trans hs (show width (d+j) m ≤ 2*width (d+j) m by omega)

theorem lock_max (T : Top d m j) (hv : ValidTop T)
    {lo x hi : Word (width (d+j) m)} (hb : Between lo x hi)
    (hs : ∀ z, Between lo z hi → outcome T x=outcome T z → rises T z ≤ rises T x) :
    locked T lo x hi := by
  cases T with
  | base => trivial
  | fork π S T =>
    apply blocked_of_max hv.1 hb
    intro z hz he
    exact hs z hz (by erw [outcome,outcome,he.1,he.2]; rfl)

/-- The two exits from the lower side of the second layer. -/
def SafeLow (π : Shuffle (2*width (d+j) m)) (U V : Top d m j)
    (x y : Word (2*width (d+j) m)) : Prop :=
  let a := leftHalf (x ∘ π)
  let b := rightHalf (x ∘ π)
  let c := leftHalf (y ∘ π)
  let e := rightHalf (y ∘ π)
  locked U (zeroWord _) a (intersect b c) ∧ locked V a b e

/-- The two exits from the upper side of the second layer. -/
def SafeHigh (π : Shuffle (2*width (d+j) m)) (U V : Top d m j)
    (x y : Word (2*width (d+j) m)) : Prop :=
  let a := leftHalf (x ∘ π)
  let b := rightHalf (x ∘ π)
  let c := leftHalf (y ∘ π)
  let e := rightHalf (y ∘ π)
  locked U a c e ∧ locked V (unite c b) e (fullWord _)

def benefit (π : Shuffle (2*width (d+j) m)) (U V : Top d m j)
    (x : Word (2*width (d+j) m)) :=
  rises U (leftHalf (x ∘ π)) + rises V (rightHalf (x ∘ π))

theorem benefit_le (π : Shuffle (2*width (d+j) m)) (U V : Top d m j)
    (x : Word (2*width (d+j) m)) : benefit π U V x ≤ 2*width (d+j) m := by
  rw [Nat.two_mul]; exact Nat.add_le_add (rises_le _ _) (rises_le _ _)

theorem equal_out {π : Shuffle (2*width (d+j) m)} (U V : Top d m j)
    {x y : Word (2*width (d+j) m)} (h : Same π x y) :
    outcome (.fork π U V) x = outcome (.fork π U V) y := by
  erw [outcome,outcome,h.1,h.2]; rfl

theorem equal_benefit {π : Shuffle (2*width (d+j) m)} (U V : Top d m j)
    {x y : Word (2*width (d+j) m)} (h : Same π x y) :
    benefit π U V x = benefit π U V y := by rw [benefit,benefit,h.1,h.2]

theorem safe_low {π : Shuffle (2*width (d+j) m)} {U V : Top d m j}
    (hv : ValidTop (.fork π U V)) {x y : Word (2*width (d+j) m)} (ho : Under x y)
    (hs : ∀ z, Under z y → outcome (.fork π U V) x=outcome (.fork π U V) z →
      benefit π U V z ≤ benefit π U V x) : SafeLow π U V x y := by
  obtain ⟨ha,hb⟩ := ordered_slots (π:=π) ho
  have hx := ordered (x ∘ π)
  constructor
  · apply lock_max U hv.2.1 ⟨bottom _,below_both.mpr ⟨hx,ha⟩⟩
    intro z hz he
    obtain ⟨hz₁,hz₂⟩ := below_both.mp hz.2
    obtain ⟨w,hw,h₀,h₁⟩ := place_low hv.1 hz₁ hz₂ hb
    have hp := hs w hw (by erw [outcome,outcome,h₀,h₁,he]; rfl)
    rw [benefit,benefit,h₀,h₁] at hp
    exact Nat.le_of_add_le_add_right hp
  · apply lock_max V hv.2.2 ⟨hx,hb⟩
    intro z hz he
    obtain ⟨w,hw,h₀,h₁⟩ := place_low hv.1 hz.1 ha hz.2
    have hp := hs w hw (by erw [outcome,outcome,h₀,h₁,he]; rfl)
    rw [benefit,benefit,h₀,h₁] at hp
    exact Nat.le_of_add_le_add_left hp

theorem safe_high {π : Shuffle (2*width (d+j) m)} {U V : Top d m j}
    (hv : ValidTop (.fork π U V)) {x y : Word (2*width (d+j) m)} (ho : Under x y)
    (hs : ∀ z, Under x z → outcome (.fork π U V) y=outcome (.fork π U V) z →
      benefit π U V z ≤ benefit π U V y) : SafeHigh π U V x y := by
  obtain ⟨ha,hb⟩ := ordered_slots (π:=π) ho
  have hy := ordered (y ∘ π)
  constructor
  · apply lock_max U hv.2.1 ⟨ha,hy⟩
    intro z hz he
    obtain ⟨w,hw,h₀,h₁⟩ := place_high hv.1 hz.2 hz.1 hb
    have hp := hs w hw (by erw [outcome,outcome,h₀,h₁,he]; rfl)
    rw [benefit,benefit,h₀,h₁] at hp
    exact Nat.le_of_add_le_add_right hp
  · apply lock_max V hv.2.2 ⟨above_both.mpr ⟨hy,hb⟩,topmost _⟩
    intro z hz he
    obtain ⟨hz₁,hz₂⟩ := above_both.mp hz.1
    obtain ⟨w,hw,h₀,h₁⟩ := place_high hv.1 hz₁ ha hz₂
    have hp := hs w hw (by erw [outcome,outcome,h₀,h₁,he]; rfl)
    rw [benefit,benefit,h₀,h₁] at hp
    exact Nat.le_of_add_le_add_left hp

end Profiles
end VariableTree
