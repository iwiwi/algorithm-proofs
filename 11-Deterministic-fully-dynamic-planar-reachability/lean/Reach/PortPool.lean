module
public import Reach.Directory

@[expose] public section

/-! A canonical carrier for the support. Its edge *type* consists
of pairs, while the actual live list is subcubic. -/
namespace Reach.Pairs
open Thirds Tape Flux Patch Cost Ports Model
variable {n : Nat} {X : Graph n}

abbrev Place (n : Nat) := Fin (6*n)
abbrev Label (n : Nat) := Place n × Place n
abbrev pairEnd (n : Nat) : Ends (Place n) (Label n) := id
def centerName (n : Nat) (x : Place n) := 4*x.val
def places (n : Nat) := List.finRange (6*n)

theorem pool_vertices (pos : 0 < n) : Universe (places n) := by
  have every (x : Place n) : x ∈ places n := by
    unfold places
    apply List.mem_iff_getElem.mpr
    refine ⟨x.val,by rw [List.length_finRange]; exact x.isLt,?_⟩
    rw [List.getElem_finRange]
    exact Fin.ext rfl
  unfold places
  refine ⟨List.pairwise_iff_getElem.mpr ?_,every,⟨⟨0,by omega⟩,every _⟩⟩
  intro i j hi hj h eq
  rw [List.getElem_finRange,List.getElem_finRange] at eq
  exact (Nat.ne_of_lt h) (congrArg Fin.val eq)

theorem name_inject (n) : Inject (centerName n) := by
  intro v w h
  apply Fin.ext
  unfold centerName at h
  omega

structure Map (n : Nat) : Type 1 where
  c : Component n
  vertex : c.V → Fin n

namespace Map
variable (g : Map n)

def address (x : g.c.ports) : Place n := ⟨g.c.a x,g.c.limit x⟩

theorem inject : Inject g.address := fun eq => g.c.inject (congrArg Fin.val eq)

def asGroup : Group n (Place n) (Label n) :=
  ⟨g.c,g.vertex,g.address,relabel g.c.support g.address⟩

theorem fits : identifies (pairEnd n) (centerName n) g.asGroup := by
  refine ⟨g.inject,?_,fun _ => rfl,fun _ => rfl⟩
  intro e f h
  let z := Naming.simple g.c.permute (g.c.f.simple g.c.simple)
  apply Naming.pair_inj g.c.inject z
  have u := congrArg (fun a : Label n => (a.1.val,a.2.val)) h
  exact u

end Map

structure Atlas (X : Graph n) : Type 1 where
  pieces : List (Map n)
  disjoint : clean (pieces.map Map.asGroup)
  represents : Represents X (pieces.map Map.asGroup)

namespace Atlas
variable (a : Atlas X)
def groups := a.pieces.map Map.asGroup

theorem family : Family (pairEnd n) (centerName n) a.groups := by
  refine ⟨a.disjoint,?_⟩
  intro g h
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
  exact v.fits

end Atlas
end Reach.Pairs
