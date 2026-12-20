module

public import Lift.Slots

/-! # Single reversals preserving both exit words -/
@[expose] public section
namespace VariableTree
open DarbouxLog SubQuadraticSort SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb

namespace Profiles

variable {k : Nat}

theorem count_increase {a b : Word k} {j : Fin k} (h₀ : a j=false) (h₁ : b j=true)
    (h : ∀ i, i ≠ j → a i = b i) : weight a < weight b := by
  have hm : ∀ l : List (Fin k), l.countP a ≤ l.countP b := by
    intro l
    induction l with
    | nil => exact Nat.le_refl _
    | cons i l ih =>
      rw [List.countP_cons,List.countP_cons]
      by_cases he : i=j
      · rw [he,h₀,h₁]; simp; omega
      · rw [h _ he]; omega
  suffices ∀ l : List (Fin k), j ∈ l → l.countP a < l.countP b from
    this _ (List.mem_finRange _)
  intro l hj
  induction l with
  | nil => cases hj
  | cons i l ih =>
    rw [List.countP_cons,List.countP_cons]
    by_cases he : i=j
    · have := hm l
      rw [he,h₀,h₁]; simp; omega
    · rw [h _ he]
      have hin := ih ((List.mem_cons.mp hj).resolve_left (Ne.symm he))
      omega

def score (π : Shuffle (2*k)) (x : Word (2*k)) (p : Word k) :=
  weight (fun i => first (x ∘ π) i == p i)

theorem score_le (π : Shuffle (2*k)) (x : Word (2*k)) (p : Word k) :
    score π x p ≤ k := weight_le _ _

def Same (π : Shuffle (2*k)) (x y : Word (2*k)) : Prop :=
  leftHalf (x ∘ π) = leftHalf (y ∘ π) ∧ rightHalf (x ∘ π) = rightHalf (y ∘ π)

theorem Same.refl (π : Shuffle (2*k)) (x : Word (2*k)) : Same π x x := ⟨rfl,rfl⟩

theorem Same.trans {π : Shuffle (2*k)} {x y z : Word (2*k)}
    (h : Same π x y) (g : Same π y z) : Same π x z := ⟨h.1.trans g.1,h.2.trans g.2⟩

def Between {n : Nat} (lo x hi : Word n) := Under lo x ∧ Under x hi

/-- The two new bits after interchanging the ends lie in their
respective intervals. -/
def Allowed (π : Shuffle (2*k)) (lo x hi : Word (2*k)) (j : Fin k) : Prop :=
  (first (lo ∘ π) j=true → second (x ∘ π) j=true) ∧
  (second (x ∘ π) j=true → first (hi ∘ π) j=true) ∧
  (second (lo ∘ π) j=true → first (x ∘ π) j=true) ∧
  (first (x ∘ π) j=true → second (hi ∘ π) j=true)

theorem reverse_pair {π : Shuffle (2*k)} (hp : π ∈ perms (2*k))
    {lo x hi : Word (2*k)} (hb : Between lo x hi) (j : Fin k)
    (ha : Allowed π lo x hi j) (p : Word k)
    (ht : first (x ∘ π) j ≠ p j) (hs : second (x ∘ π) j = p j) :
    ∃ y, Between lo y hi ∧ Same π x y ∧ score π x p < score π y p := by
  obtain ⟨y,hy,hy'⟩ := fill hp
    (fun i => if i=j then second (x ∘ π) i else first (x ∘ π) i)
    (fun i => if i=j then first (x ∘ π) i else second (x ∘ π) i)
  refine ⟨y,?_,?_,?_⟩
  · obtain ⟨hl,hh⟩ := hb
    rw [under_slots hp] at hl hh
    rw [Between,under_slots hp,under_slots hp,hy,hy']
    refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> intro i <;> by_cases he : i=j
    · simpa only [he, ↓reduceIte] using ha.1
    · simpa only [he, ↓reduceIte] using hl.1 i
    · simpa only [he, ↓reduceIte] using ha.2.2.1
    · simpa only [he, ↓reduceIte] using hl.2 i
    · simpa only [he, ↓reduceIte] using ha.2.1
    · simpa only [he, ↓reduceIte] using hh.1 i
    · simpa only [he, ↓reduceIte] using ha.2.2.2
    · simpa only [he, ↓reduceIte] using hh.2 i
  · constructor <;> funext i
    · rw [lo_eq,lo_eq,hy,hy']
      by_cases he : i=j <;> simp only [he,↓reduceIte,Bool.and_comm]
    · rw [hi_eq,hi_eq,hy,hy']
      by_cases he : i=j <;> simp only [he,↓reduceIte,Bool.or_comm]
  · unfold score
    apply count_increase (j:=j)
    · simp [ht]
    · simp [hy,hs]
    · intro i hi; simp [hy,hi]

def zeroWord (n : Nat) : Word n := fun _ => false
def fullWord (n : Nat) : Word n := fun _ => true

theorem bottom {n : Nat} (x : Word n) : Under (zeroWord n) x := by simp [Under,zeroWord]
theorem topmost {n : Nat} (x : Word n) : Under x (fullWord n) := by simp [Under,fullWord]

end Profiles
end VariableTree
