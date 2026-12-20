module

public import Lift.Condition

/-! # Fixed wiring for stopped trees -/
@[expose] public section
namespace VariableTree
open DarbouxLog SubQuadraticSort SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit


variable {n m : Nat}

def Injective (W : Fin n → Nat) := ∀ i j, W i = W j → i=j

def Uses (W : Fin n → Nat) (s : Net) : Prop :=
  ∀ g ∈ s, g.1 < g.2 ∧ (∃ i, W i = g.1) ∧ ∃ j, W j = g.2

def mismatch (W : Fin n → Nat) (x y : Bits) :=
  weight (fun i => x (W i) != y (W i))

def glue (W : Fin n → Nat) (x y : Bits) : Bits :=
  fun i => if i ∈ (List.finRange n).map W then x i else y i

def combine (W : Fin n → Nat) (X Y : List Bits) :=
  X.flatMap (fun x => Y.map (glue W x))

theorem combine_length (W : Fin n → Nat) (X Y : List Bits) :
    (combine W X Y).length = X.length*Y.length := by
  induction X with
  | nil => simp [combine]
  | cons a X ih =>
    simp only [combine,List.flatMap_cons,List.length_append,List.length_map] at ih ⊢
    rw [ih,List.length_cons,Nat.add_mul]; omega

theorem combine_mem (W : Fin n → Nat) {X Y : List Bits} {x y : Bits} (hx : x ∈ X) (hy : y ∈ Y) :
    glue W x y ∈ combine W X Y :=
  List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩

def uniform (b : Bool) : Bits := fun _ => b
def couple : List Bits := [uniform false,uniform true]

theorem majority (W : Fin n → Nat) (x : Bits) :
    ∃ y ∈ couple, mismatch W x y = minority (x ∘ W) := by
  have h₁ : mismatch W x (uniform false) = weight (x ∘ W) := by
    simp only [mismatch,uniform,Function.comp_def,Bool.bne_false]
  have h₂ : mismatch W x (uniform true) = n-weight (x ∘ W) := by
    have hc : ∀ s : List (Fin n),
        s.countP (fun i => x (W i) != true) + s.countP (x ∘ W) = s.length := by
      intro s
      induction s with
      | nil => rfl
      | cons i s ih =>
        simp only [List.countP_cons,List.length_cons,Function.comp_apply]
        grind
    have := hc (List.finRange n)
    rw [List.length_finRange] at this
    simp only [mismatch,uniform,weight]; omega
  unfold minority
  rw [Nat.min_def]; split
  · exact ⟨_,.head _,h₁⟩
  · exact ⟨_,.tail _ (.head _),h₂⟩

theorem weights (U : Fin (2*n) → Nat) (f : Bits) :
    weight (f ∘ U) = weight (f ∘ leftWires U) + weight (f ∘ rightWires U) := by
  rw [← weight_leftHalf_add_rightHalf]
  unfold weight
  suffices ∀ s : List (Fin n), s.countP (leftHalf (f ∘ U)) + s.countP (rightHalf (f ∘ U)) =
      s.countP (f ∘ leftWires U) + s.countP (f ∘ rightWires U) from this _
  intro s
  induction s with
  | nil => rfl
  | cons i s ih =>
    rw [List.countP_cons,List.countP_cons,List.countP_cons,List.countP_cons]
    simp only [leftHalf,rightHalf,Function.comp_def,leftWires,rightWires] at ih ⊢
    simp only [Nat.min_def,Nat.max_def] at ih ⊢; grind

theorem split_mismatch (W : Fin (2*n) → Nat) {π : Fin (2*n) → Fin (2*n)}
    (hp : π ∈ perms (2*n)) (x y : Bits) :
    mismatch W x y =
      mismatch (leftWires (W ∘ π)) x y + mismatch (rightWires (W ∘ π)) x y := by
  let f : Bits := fun i => x i != y i
  exact (weight_comp_perm hp (f ∘ W)).symm.trans (weights (W ∘ π) f)

theorem Uses.frame {W : Fin n → Nat} {s : Net} (hs : Uses W s) (x : Bits)
    {i : Nat} (hi : ∀ j, W j ≠ i) : applyCEs s x i = x i := by
  apply applyCEs_frame
  intro g hg
  obtain ⟨_,⟨j,hj⟩,⟨k,hk⟩⟩ := hs g hg
  exact ⟨hj ▸ hi j,hk ▸ hi k⟩

theorem Uses.lifted {W : Fin n → Nat} {B : Fin m → Nat} {s : Net}
    (hs : Uses W s) (he : ∀ i, ∃ j, B j = W i) : Uses B s := by
  intro g hg
  obtain ⟨h,⟨i,hi⟩,⟨j,hj⟩⟩ := hs g hg
  exact ⟨h,hi ▸ he i,hj ▸ he j⟩

theorem Uses.append {W : Fin n → Nat} {s t : Net}
    (hs : Uses W s) (ht : Uses W t) : Uses W (s++t) :=
  fun g hg => (List.mem_append.mp hg).elim (hs g) (ht g)

theorem Uses.layer {W : Fin (2*n) → Nat} (hW : Injective W) :
    Uses W (pairGates W) ∧ (∀ i, ∃ j, W j = leftWires W i) ∧
      (∀ i, ∃ j, W j = rightWires W i) := by
  have hh : ∀ i : Fin n, leftWires W i < rightWires W i ∧
      (∃ j, W j = leftWires W i) ∧ (∃ j, W j = rightWires W i) := by
    intro i
    let a : Fin (2*n) := ⟨2*i.val,by omega⟩
    let b : Fin (2*n) := ⟨2*i.val+1,by omega⟩
    have hn : W a ≠ W b := by
      intro he
      have he' : 2*i.val = 2*i.val+1 := congrArg Fin.val (hW a b he)
      omega
    change min (W a) (W b) < max (W a) (W b) ∧
      (∃ j, W j = min (W a) (W b)) ∧ (∃ j, W j = max (W a) (W b))
    rw [Nat.min_def,Nat.max_def]
    split
    · exact ⟨by omega,⟨a,rfl⟩,⟨b,rfl⟩⟩
    · exact ⟨by omega,⟨b,rfl⟩,⟨a,rfl⟩⟩
  refine ⟨?_,fun i => (hh i).2.1,fun i => (hh i).2.2⟩
  intro g hg
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
  exact hh i

end VariableTree
