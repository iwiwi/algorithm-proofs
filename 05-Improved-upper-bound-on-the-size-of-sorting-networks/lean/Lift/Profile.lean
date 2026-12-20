module

public import Lift.Condition

/-! # Profiles determined by the leaf counts -/
@[expose] public section
namespace VariableTree
open DarbouxLog SubQuadraticSort SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb

namespace Profiles

inductive Panel (α : Type) : Nat → Type where
  | leaf (x : α) : Panel α 0
  | fork {d} (u v : Panel α d) : Panel α (d+1)
  deriving DecidableEq

abbrev DataAt (d : Nat) := Panel Nat d

variable {d m n : Nat}

def render : {d m : Nat} → (T : Tree d m) → Word (width d m) → Panel (Word m) d
  | 0, _, .leaf _, x => .leaf x
  | _+1, _, .node π S T, x =>
      .fork (render S (leftHalf (x ∘ π))) (render T (rightHalf (x ∘ π)))

def loads : {d : Nat} → Panel (Word m) d → DataAt d
  | 0, .leaf x => .leaf (weight x)
  | _+1, .fork u v => .fork (loads u) (loads v)

def read (T : Tree d m) (x : Word (width d m)) := loads (render T x)

theorem read_leaf (x : Word (width 0 m)) : read (.leaf m) x = .leaf (weight x) := rfl
theorem read_fork (π : Fin (width (d+1) m) → Fin (width (d+1) m)) (S T : Tree d m)
    (x : Word (width (d+1) m)) :
    read (.node π S T) x =
      .fork (read S (leftHalf (x ∘ π))) (read T (rightHalf (x ∘ π))) := rfl

def load : {d : Nat} → DataAt d → Nat
  | 0, .leaf a => a
  | _+1, .fork u v => load u + load v

theorem load_read (T : Tree d m) (h : ValidTree T) (x : Word (width d m)) :
    load (read T x) = weight x := by
  induction T with
  | leaf => rfl
  | node π S T ihS ihT =>
    obtain ⟨hp,hs,ht⟩ := h
    rw [read_fork,load, ihS hs, ihT ht,weight_leftHalf_add_rightHalf]
    exact weight_comp_perm hp x

def panels (m : Nat) : (d : Nat) → List (DataAt d)
  | 0 => (List.range (m+1)).map .leaf
  | d+1 => (panels m d).flatMap (fun u => (panels m d).map (.fork u))

theorem read_mem (T : Tree d m) (x : Word (width d m)) : read T x ∈ panels m d := by
  induction T with
  | leaf =>
    rw [read_leaf,panels]
    exact List.mem_map.mpr ⟨_,List.mem_range.mpr (Nat.lt_succ_of_le (weight_le _ x)),rfl⟩
  | node π S T ihS ihT =>
    rw [read_fork,panels]
    exact List.mem_flatMap.mpr ⟨_,ihS _,List.mem_map.mpr ⟨_,ihT _,rfl⟩⟩

private theorem count_pairs (u v : List (DataAt d)) :
    (u.flatMap (fun p => v.map (Panel.fork p))).length = u.length*v.length := by
  induction u with
  | nil => simp
  | cons a t ih =>
    rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul]
    omega

theorem count_panels (m d : Nat) : (panels m d).length = (m+1)^(2^d) := by
  induction d with
  | zero => simp [panels]
  | succ d ih => rw [panels,count_pairs,ih,Nat.pow_succ 2 d,Nat.mul_two,Nat.pow_add]

/-- A rational indicator. -/
noncomputable def ind (P : Prop) : Rat := by classical exact if P then 1 else 0

theorem ind_of {P : Prop} (h : P) : ind P = 1 := by simp [ind,h]
theorem ind_not {P : Prop} (h : ¬P) : ind P = 0 := by simp [ind,h]
theorem ind_nn (P : Prop) : 0 ≤ ind P := by unfold ind; split <;> decide
theorem ind_le (P : Prop) : ind P ≤ 1 := by unfold ind; split <;> decide

theorem ind_and (P Q : Prop) : ind (P ∧ Q) = ind P * ind Q := by
  by_cases h : P
  · rw [ind_of h,Rat.one_mul]; simp [h]
  · rw [ind_not h, Rat.zero_mul, ind_not (fun he => h he.1)]

theorem ind_fork (u v a b : DataAt d) :
    ind (Panel.fork u v = .fork a b) = ind (u=a)*ind (v=b) := by
  rw [Panel.fork.injEq,ind_and]

end Profiles
end VariableTree
