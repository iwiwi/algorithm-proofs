module

public import Interval.FormatTheorem

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Census

theorem spatial_size (x : Tree τ) : (spatial x).length = vertices x := by
  induction x with
  | empty => rfl
  | node n x l r il ir => simp only [spatial,vertices,List.length_cons,List.length_append,il,ir]; omega

theorem cell_size (x : Slots τ) : (cells x).length = nodes x := by
  induction x with
  | nil | item => rfl
  | fork l r il ir => simp only [cells,nodes,List.length_cons,List.length_append,il,ir]; omega

theorem left (s : Slots τ) : cells s.left ⊆ cells s := by
  cases s <;> simp [Slots.left,cells,List.subset_def] <;> grind

theorem right (s : Slots τ) : cells s.right ⊆ cells s := by
  cases s <;> simp [Slots.right,cells,List.subset_def] <;> grind

def root : Role τ → List (Slots τ)
  | .stop => []
  | .own s | .parent s | .cursor s | .shared s | .echo s => [s]

def roots (rs : List (Role τ)) := rs.flatMap root

theorem Sound.cover {rs : List (Role τ)} (h : Sound rs) :
    (roots rs).flatMap cells ⊆ pool rs := by
  unfold roots pool
  induction h <;>
    simp only [List.flatMap_cons,List.flatMap_nil,root,keep,List.nil_append,
      List.cons_append,List.subset_def,List.mem_append,List.mem_cons] at * <;> grind

theorem View.unit (x : View τ) : x.plus (blank τ) = x := by
  simp [plus,blank]
theorem View.unit' (x : View τ) : (blank τ).plus x = x := rfl
theorem View.assoc (x y z : View τ) : (x.plus y).plus z = x.plus (y.plus z) := by
  simp [plus]

structure Held (x : View τ) (m : Nat) : Prop where
  loans : Sound x.roles
  backing : ∃ h, rows x.forest ⊆ h ∧ h.length+(pool x.roles).length ≤ m

end Census
end Engine
end Interval.Live
