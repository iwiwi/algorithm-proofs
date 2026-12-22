module
public import Reach.ChaseFuel

@[expose] public section

/-! Executable traversal of finite tries. The bound only guarantees termination of this functional evaluator. The verified word program stops on equality. -/
namespace Reach.Chase
open Tape Alg Word
variable {X : Type} {f : Nat → Nat} {x y z k : Nat} {L R : List Nat}

def stored : Tree X → List X
  | .tip => []
  | .node v l r => v.toList ++ stored l ++ stored r

def slots : Tree X → Nat
  | .tip => 0
  | .node _ l r => 1 + slots l + slots r

theorem length_stored (t : Tree X) : (stored t).length ≤ slots t := by
  induction t with
  | tip => exact Nat.le_refl _
  | node v l r h g => cases v <;> simp [stored,slots] <;> omega

theorem covered {T : Tree X} {v : X} {l : List Bool} (h : T.getAt l = some v) : v ∈ stored T := by
  induction T generalizing l with
  | tip =>
    rw [Tree.getAt,Tree.sub_tip] at h
    cases h
  | node a s t left right =>
    rw [stored]
    cases l with
    | nil =>
      change a = some v at h; subst a; simp
    | cons b l =>
      cases b
      · exact List.mem_append_left _ (List.mem_append_right _ (left (l:=l) h))
      exact List.mem_append_right _ (right (l:=l) h)

def walk (T : Tree X) (r : X → Nat) (d : X) (x y : Nat) :=
  (trial (fun z => r ((T.get z).getD d)) y (slots T + 2) x).getD []

theorem walk_eq (T : Tree X) (r : X → Nat) (d : X) (x y : Nat) :
    walk T r d x y = follow (fun z => r ((T.get z).getD d)) x y := by
  let f := fun z => r ((T.get z).getD d)
  have g (i) : f i ∈ r d :: (stored T).map r := by
    unfold f
    cases h : T.get i with
    | none => exact .head _
    | some v => exact .tail _ (List.mem_map_of_mem (covered h))
  have ends (l : List Nat) (h : Until f x y l) : l.length ≤ slots T + 2 := by
    have m := range_length h g
    rw [List.length_cons,List.length_map] at m
    have := length_stored T
    omega
  change (trial f y (slots T + 2) x).getD [] = follow f x y
  cases u : trial f y (slots T + 2) x with
  | some l => exact (follows (trial_sound u)).symm
  | none =>
    have v : ¬∃ l, Until f x y l := by
      rintro ⟨l,t⟩
      have := trial_complete t (ends l t)
      rw [u] at this
      contradiction
    rw [follow,dite_eq_right v]; rfl

end Reach.Chase
