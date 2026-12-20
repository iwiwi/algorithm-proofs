module

public import Lift.Compatible

/-! # Realizing a proposed change to one pair of exit words -/
@[expose] public section
namespace VariableTree
open DarbouxLog SubQuadraticSort SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb

namespace Profiles

variable {n : Nat}

def route (π : Shuffle (2*n)) (x : Word (2*n)) (a b : Word n) (i : Fin n) :=
  if first (x ∘ π) i then b i else a i

theorem routed {π : Shuffle (2*n)} (hp : π ∈ perms (2*n))
    {a b : Word n} (ho : Under a b) (x : Word (2*n)) :
    ∃ y : Word (2*n), leftHalf (y ∘ π)=a ∧ rightHalf (y ∘ π)=b ∧
      first (y ∘ π)=route π x a b ∧ second (y ∘ π)=route π x b a := by
  obtain ⟨y,hy,hy'⟩ := fill hp (route π x a b) (route π x b a)
  refine ⟨y,?_,?_,hy,hy'⟩
  · funext i; rw [lo_eq,hy,hy',route,route]
    have := ho i
    revert this; cases a i <;> cases b i <;> cases first (x ∘ π) i <;> decide
  · funext i; rw [hi_eq,hy,hy',route,route]
    have := ho i
    revert this; cases a i <;> cases b i <;> cases first (x ∘ π) i <;> decide

theorem place_low {π : Shuffle (2*n)} (hp : π ∈ perms (2*n))
    {x : Word (2*n)} {a b : Word n} (ho : Under a b)
    (ha : Under a (leftHalf (x ∘ π))) (hb : Under b (rightHalf (x ∘ π))) :
    ∃ y : Word (2*n), Under y x ∧ leftHalf (y ∘ π)=a ∧ rightHalf (y ∘ π)=b := by
  obtain ⟨y,h₁,h₂,h₃,h₄⟩ := routed hp ho x
  refine ⟨y,?_,h₁,h₂⟩
  rw [under_slots hp,h₃,h₄]
  constructor <;> intro i <;> rw [route] <;> have h := ha i <;> have g := hb i <;>
    rw [lo_eq] at h <;> rw [hi_eq] at g <;>
    revert h g <;> cases first (x ∘ π) i <;> cases second (x ∘ π) i <;> simp_all only
      [Bool.false_eq_true,↓reduceIte,Bool.and_false,Bool.and_true,Bool.or_false,Bool.or_true,
       implies_true]

theorem place_high {π : Shuffle (2*n)} (hp : π ∈ perms (2*n))
    {x : Word (2*n)} {a b : Word n} (ho : Under a b)
    (ha : Under (leftHalf (x ∘ π)) a) (hb : Under (rightHalf (x ∘ π)) b) :
    ∃ y : Word (2*n), Under x y ∧ leftHalf (y ∘ π)=a ∧ rightHalf (y ∘ π)=b := by
  obtain ⟨y,h₁,h₂,h₃,h₄⟩ := routed hp ho x
  refine ⟨y,?_,h₁,h₂⟩
  rw [under_slots hp,h₃,h₄]
  constructor <;> intro i <;> rw [route] <;> have h := ha i <;> have g := hb i <;>
    rw [lo_eq] at h <;> rw [hi_eq] at g <;>
    revert h g <;> cases first (x ∘ π) i <;> cases second (x ∘ π) i <;>
    simp <;> grind

def intersect (x y : Word n) : Word n := fun i => x i && y i
def unite (x y : Word n) : Word n := fun i => x i || y i

theorem below_both {a x y : Word n} : Under a (intersect x y) ↔ Under a x ∧ Under a y := by
  simp only [Under,intersect,Bool.and_eq_true]
  exact ⟨fun h => ⟨fun i hi => (h i hi).1,fun i hi => (h i hi).2⟩,
    fun h i hi => ⟨h.1 i hi,h.2 i hi⟩⟩

theorem above_both {a x y : Word n} : Under (unite x y) a ↔ Under x a ∧ Under y a := by
  simp only [Under,unite,Bool.or_eq_true]
  exact ⟨fun h => ⟨fun i hi => h i (.inl hi),fun i hi => h i (.inr hi)⟩,
    fun h i hi => hi.elim (h.1 i) (h.2 i)⟩

/-- The third-layer orientation test. Each pair read as 01 has
either a blocked target or a blocked source. -/
def Blocked (π : Shuffle (2*n)) (lo x hi : Word (2*n)) : Prop :=
  ∀ i, first (x ∘ π) i=false → second (x ∘ π) i=true →
    first (hi ∘ π) i=false ∨ second (lo ∘ π) i=true

def rise (π : Shuffle (2*n)) (x : Word (2*n)) := score π x (fullWord n)

theorem blocked_of_max {π : Shuffle (2*n)} (hp : π ∈ perms (2*n))
    {lo x hi : Word (2*n)} (hb : Between lo x hi)
    (hs : ∀ z, Between lo z hi → Same π x z → rise π z ≤ rise π x) : Blocked π lo x hi := by
  intro i ht hu
  by_cases hx : first (hi ∘ π) i=false
  · exact .inl hx
  by_cases hy : second (lo ∘ π) i=true
  · exact .inr hy
  have ha : Allowed π lo x hi i :=
    ⟨fun _ => hu,fun _ => by grind,fun h => (hy h).elim,by simp [ht]⟩
  obtain ⟨z,hz,he,hgt⟩ := reverse_pair hp hb i ha (fullWord _)
    (by simp [ht,fullWord]) hu
  exact (Nat.not_le.mpr hgt (hs z hz he)).elim

end Profiles
end VariableTree
