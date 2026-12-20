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

/- Every host cell is represented by the value seen at its root.
A child is a reference to a cell with that denotation. Repeated
denotations do not lead to a discount for the owning occurrences. -/
def spatial : Tree τ → List (Tree τ)
  | .empty => []
  | .node n x l r => .node n x l r :: (spatial l ++ spatial r)

def rows (roots : List (Tree τ)) := roots.flatMap spatial

theorem spatial_size (x : Tree τ) : (spatial x).length = vertices x := by
  induction x with
  | empty => rfl
  | node n x l r il ir => simp only [spatial,vertices,List.length_cons,List.length_append,il,ir]; omega

/-- none reserves the trie parent during an assignment. -/
abbrev Row (τ : Domain) := Option (Slots τ)
def cells : Slots τ → List (Row τ)
  | .nil => []
  | .item v => [some (.item v)]
  | .fork l r => some (.fork l r) :: (cells l ++ cells r)

theorem cell_size (x : Slots τ) : (cells x).length = nodes x := by
  induction x with
  | nil | item => rfl
  | fork l r il ir => simp only [cells,nodes,List.length_cons,List.length_append,il,ir]; omega

theorem left (s : Slots τ) : cells s.left ⊆ cells s := by
  cases s <;> simp [Slots.left,cells,List.subset_def] <;> grind

theorem right (s : Slots τ) : cells s.right ⊆ cells s := by
  cases s <;> simp [Slots.right,cells,List.subset_def] <;> grind

/-- The cursor uses a subtree of the following owner. A shared
root can be followed by its duplicate during evacuation. Barriers
separate the return from the outer stack. -/
inductive Role (τ : Domain) where
  | own (s : Slots τ)
  | parent (s : Slots τ)
  | cursor (s : Slots τ)
  | shared (s : Slots τ)
  | echo (s : Slots τ)
  | stop

def root : Role τ → List (Slots τ)
  | .stop => []
  | .own s | .parent s | .cursor s | .shared s | .echo s => [s]

def keep : Role τ → List (Row τ)
  | .own s | .shared s => cells s
  | .parent s => none :: cells s
  | _ => []

def pool (rs : List (Role τ)) := rs.flatMap keep
def roots (rs : List (Role τ)) := rs.flatMap root

inductive Sound : List (Role τ) → Prop where
  | nil : Sound []
  | own {rs} (s) : Sound rs → Sound (.own s::rs)
  | parent {rs} (s) : Sound rs → Sound (.parent s::rs)
  | stop {rs} : Sound rs → Sound (.stop::rs)
  | cursor {s t rs} : cells s ⊆ cells t → Sound rs → Sound (.cursor s::.own t::rs)
  | shared {rs} (s) : Sound rs → Sound (.shared s::rs)
  | echo {rs} (s) : Sound rs → Sound (.shared s::.echo s::rs)

theorem Sound.cover {rs : List (Role τ)} (h : Sound rs) :
    (roots rs).flatMap cells ⊆ pool rs := by
  unfold roots pool
  induction h <;>
    simp only [List.flatMap_cons,List.flatMap_nil,root,keep,List.nil_append,
      List.cons_append,List.subset_def,List.mem_append,List.mem_cons] at * <;> grind

/-- Trees are immutable during a call. Slot parents can be rewritten. -/
structure View (τ : Domain) where
  forest : List (Tree τ)
  roles : List (Role τ)

def blank (τ : Domain) : View τ := ⟨[],[]⟩
def View.plus (x y : View τ) : View τ := ⟨x.forest++y.forest,x.roles++y.roles⟩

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
