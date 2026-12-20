module

public import Lift.Wiring

/-! # Splitting an approximation problem into its two child problems -/
@[expose] public section
namespace VariableTree
open DarbouxLog SubQuadraticSort SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit


variable {n : Nat} {π : Fin (2*n) → Fin (2*n)}
variable {W : Fin (2*n) → Nat} {s t : Net}

theorem combine_error {U V : Fin n → Nat} (h : ∀ i j, U i ≠ V j)
    (x y z : Bits) :
    mismatch U x (glue U y z) = mismatch U x y ∧
    mismatch V x (glue U y z) = mismatch V x z := by
  have hh : ∀ i, glue U y z (U i) = y (U i) :=
    fun i => ite_eq_left (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)
  have hg : ∀ j, glue U y z (V j) = z (V j) := by
    intro j
    have : V j ∉ (List.finRange n).map U := by
      intro hj
      obtain ⟨i,_,e⟩ := List.mem_map.mp hj
      exact h i j e
    simp only [glue,this,↓reduceIte]
  simp only [mismatch,hh,hg]; exact ⟨trivial,trivial⟩

theorem mismatch_same {W : Fin n → Nat} {x z : Bits} (h : ∀ i, x (W i) = z (W i)) (y : Bits) :
    mismatch W x y = mismatch W z y := by simp only [mismatch,h]

theorem split_input (U : Fin (2*n) → Nat) (hi : Injective U) (x : Bits) :
    applyCEs (pairGates U) x ∘ leftWires U = leftHalf (x ∘ U) ∧
    applyCEs (pairGates U) x ∘ rightWires U = rightHalf (x ∘ U) :=
  ⟨funext (fun i => (applyCEs_pairGates hi x i).1),
   funext (fun i => (applyCEs_pairGates hi x i).2)⟩

theorem compiled (hp : π ∈ perms (2*n)) (hi : Injective (W ∘ π))
    (hs : Uses (leftWires (W ∘ π)) s) (ht : Uses (rightWires (W ∘ π)) t)
    (x y z : Bits) :
    let U := W ∘ π
    let v := applyCEs (pairGates U) x
    mismatch W (applyCEs ((pairGates U ++ s) ++ t) x) (glue (leftWires U) y z) =
    mismatch (leftWires U) (applyCEs s v) y + mismatch (rightWires U) (applyCEs t v) z := by
  intro U v
  have disj := leftWires_disjoint_rightWires hi
  have hv : applyCEs s v ∘ rightWires U = v ∘ rightWires U :=
    funext (fun j => hs.frame _ (fun i => disj i j))
  have he : ∀ i, applyCEs t (applyCEs s v) (leftWires U i) = applyCEs s v (leftWires U i) :=
    fun i => ht.frame _ (fun j => Ne.symm (disj i j))
  have hf : ∀ i, applyCEs t (applyCEs s v) (rightWires U i) = applyCEs t v (rightWires U i) := by
    clear he
    have aux : ∀ (t : Net) (a b : Bits), Uses (rightWires U) t →
        (∀ i, a (rightWires U i)=b (rightWires U i)) →
        ∀ i, applyCEs t a (rightWires U i)=applyCEs t b (rightWires U i) := by
      intro t
      induction t with
      | nil => exact fun _ _ _ h => h
      | cons g t ih =>
        obtain ⟨i,j⟩ := g
        intro a b h h'
        obtain ⟨_,⟨k,hk⟩,⟨l,hl⟩⟩ := h _ (.head _)
        have h₁ : a i = b i := by rw [← show rightWires U k = i from hk,h']
        have h₂ : a j = b j := by rw [← show rightWires U l = j from hl,h']
        apply ih (applyCE i j a) (applyCE i j b) (fun g hg => h _ (.tail _ hg))
        intro m; simp only [applyCE,h₁,h₂,h']
    exact aux t _ _ ht (fun i => congrFun hv i)
  rw [applyCEs_append,applyCEs_append,split_mismatch W hp]
  obtain ⟨hl,hr⟩ := combine_error disj (applyCEs t (applyCEs s v)) y z
  rw [hl,hr,mismatch_same he y,mismatch_same hf z]

end VariableTree
