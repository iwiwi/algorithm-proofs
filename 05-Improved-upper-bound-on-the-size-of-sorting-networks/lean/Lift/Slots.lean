module

public import Lift.Preference

/-! # Indexing shuffled pairs and lifting a pair of ordered words -/
@[expose] public section
namespace VariableTree
open DarbouxLog SubQuadraticSort SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb

namespace Profiles

variable {n k : Nat}

/-- We use maps in the direction from shuffled to original positions. -/
abbrev Shuffle (n : Nat) := Fin n → Fin n
def Under (x y : Word n) := ∀ i, x i = true → y i = true

theorem Under.refl (x : Word n) : Under x x := fun _ h => h

theorem Under.trans {x y z : Word n} (h : Under x y) (g : Under y z) : Under x z :=
  fun i hi => g i (h i hi)

def aPos (i : Fin n) : Fin (2*n) := ⟨2*i.val, by omega⟩
def bPos (i : Fin n) : Fin (2*n) := ⟨2*i.val+1, by omega⟩

def first (x : Word (2*n)) (i : Fin n) := x (aPos i)
def second (x : Word (2*n)) (i : Fin n) := x (bPos i)
def mixed (x : Word (2*n)) (i : Fin n) := first x i != second x i

theorem lo_eq (x : Word (2*n)) (i : Fin n) :
    leftHalf x i = (first x i && second x i) := rfl
theorem hi_eq (x : Word (2*n)) (i : Fin n) :
    rightHalf x i = (first x i || second x i) := rfl

theorem ordered (x : Word (2*n)) : Under (leftHalf x) (rightHalf x) := by
  intro i; rw [lo_eq,hi_eq]
  cases first x i <;> cases second x i <;> decide

theorem each_pair (i : Fin (2*n)) : ∃ j : Fin n, i=aPos j ∨ i=bPos j := by
  refine ⟨⟨i.val/2,by omega⟩,?_⟩
  simp only [aPos,bPos,Fin.ext_iff]
  omega

theorem each_slot {π : Shuffle (2*n)} (h : π ∈ perms (2*n)) (i : Fin (2*n)) :
    ∃ j : Fin n, i=π (aPos j) ∨ i=π (bPos j) := by
  obtain ⟨k,rfl⟩ := (perms_bijective h).2 i
  obtain ⟨j,hj|hj⟩ := each_pair k
  · exact ⟨_,.inl (congrArg _ hj)⟩
  · exact ⟨_,.inr (congrArg _ hj)⟩

theorem under_slots {π : Shuffle (2*n)} (h : π ∈ perms (2*n)) {x y : Word (2*n)} :
    Under x y ↔
    Under (first (x ∘ π)) (first (y ∘ π)) ∧ Under (second (x ∘ π)) (second (y ∘ π)) := by
  constructor
  · intro he; exact ⟨fun _ => he _, fun _ => he _⟩
  · rintro ⟨ha,hb⟩ i
    obtain ⟨j,rfl|rfl⟩ := each_slot h i
    · exact ha j
    · exact hb j

theorem ordered_slots {π : Shuffle (2*n)} {x y : Word (2*n)} (h : Under x y) :
    Under (leftHalf (x ∘ π)) (leftHalf (y ∘ π)) ∧
    Under (rightHalf (x ∘ π)) (rightHalf (y ∘ π)) := by
  have a : Under (first (x ∘ π)) (first (y ∘ π)) := fun _ => h _
  have b : Under (second (x ∘ π)) (second (y ∘ π)) := fun _ => h _
  constructor
  · intro i
    rw [lo_eq,lo_eq,Bool.and_eq_true,Bool.and_eq_true]
    exact fun h => ⟨a _ h.1,b _ h.2⟩
  · intro i
    rw [hi_eq,hi_eq,Bool.or_eq_true,Bool.or_eq_true]
    exact Or.imp (a _) (b _)

def weave (a b : Word n) (i : Fin (2*n)) : Bool :=
  if i.val%2=0 then a ⟨i.val/2, by omega⟩ else b ⟨i.val/2,by omega⟩

theorem weave_first (a b : Word n) : first (weave a b)=a := by
  funext i
  unfold first weave aPos; simp only
  rw [ite_eq_left (by omega)]
  congr 1; exact Fin.ext (by simp)

theorem weave_second (a b : Word n) : second (weave a b)=b := by
  funext i
  unfold second weave bPos; simp only
  rw [ite_eq_right (by omega)]
  congr 1; exact Fin.ext (by simp; omega)

theorem preshuffle {π : Shuffle n} (h : π ∈ perms n) (a : Word n) :
    ∃ x : Word n, x ∘ π = a := by
  obtain ⟨hinj,hsurj⟩ := perms_bijective h
  let σ i := Classical.choose (hsurj i)
  have he : ∀ i, σ (π i)=i := fun i => hinj _ _ (Classical.choose_spec (hsurj _))
  refine ⟨a ∘ σ,?_⟩
  funext i; simp [Function.comp,he]

theorem fill {π : Shuffle (2*n)} (h : π ∈ perms (2*n)) (a b : Word n) :
    ∃ x : Word (2*n), first (x ∘ π)=a ∧ second (x ∘ π)=b := by
  obtain ⟨x,hx⟩ := preshuffle h (weave a b)
  exact ⟨x,by rw [hx,weave_first],by rw [hx,weave_second]⟩

/-- Arbitrary orders of the mixed root comparisons may be imposed last. -/
theorem lift_order {π : Shuffle (2*n)} (h : π ∈ perms (2*n))
    {a b : Word n} (ho : Under a b) (p : Word n) :
    ∃ x : Word (2*n), leftHalf (x ∘ π)=a ∧ rightHalf (x ∘ π)=b ∧
      Agrees (mixed (x ∘ π)) (first (x ∘ π)) p := by
  obtain ⟨x,ha,hb⟩ := fill h (fun i => if p i then b i else a i)
    (fun i => if p i then a i else b i)
  refine ⟨x,?_,?_,?_⟩
  · funext i; rw [lo_eq,ha,hb]
    have := ho i
    revert this; dsimp only; cases a i <;> cases b i <;> cases p i <;> decide
  · funext i; rw [hi_eq,ha,hb]
    have := ho i
    revert this; dsimp only; cases a i <;> cases b i <;> cases p i <;> decide
  · intro i; rw [mixed,ha,hb]
    have := ho i
    revert this; dsimp only; cases a i <;> cases b i <;> cases p i <;> decide

end Profiles
end VariableTree
