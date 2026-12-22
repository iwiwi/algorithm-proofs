module
public import Reach.Guide

@[expose] public section

/-! Generate a guide independently of any directions. The surface
and all vertex clusters are prior to the choice of the actual bits. -/
namespace Reach.Tape
open Flux
variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
    {p : Ends V E} {d : Ends F E} {L : List E} {r : Dart E → Dart E}
    {j : V → Nat} {a : Signal V} {t : PredV E} {B W N H : Nat}

def Guided (p : Ends V E) (d : Ends F E) (r : Dart E → Dart E) (L : List E)
    (j : V → Nat) (B W : Nat) (a : Signal V) (N H : Nat) :=
  ∃ R : Panel (relabel p j) d r L, Encodes (p := p) a j R ∧
    ∃ l : Layout, l.leaves = N ∧ l.height = H ∧ Guide B W R l

theorem Shape.guide (o : Shape p L t W a N H) (g : Drawing p d r L j B t) :
    Guided p d r L j B W a N H := by
  induction o with
  | @leaf a ne q tags bound short acyclic =>
    have flat := gradients_map acyclic g.labels
    obtain ⟨R,z⟩ := fabric g ne q tags (.inr flat)
    have tiny : R.edges.length ≤ 3 := by rw [Panel.edges,z.keep]; exact short
    have f : exactGradients (relabel p j) R.edges := by rw [Panel.edges,z.keep]; exact flat
    exact ⟨R,z,_,rfl,rfl,.leaf (z.bounded g.limit) (z.perimeter bound) tiny f⟩
  | @fork a c n h z uniq edge tree child ih =>
    have paths := z.together g.all (fun i => (child i).connected g.all)
    obtain ⟨R,code⟩ := fabric g z.inhabited paths uniq (.inl tree)
    unfold Guided at ih
    let C := fun i => Classical.choose (ih i)
    have U : ∀ i, Encodes (p := p) (c i) j (C i) := fun i => (Classical.choose_spec (ih i)).1
    let l := fun i => Classical.choose (Classical.choose_spec (ih i)).2
    have k : ∀ i, (l i).leaves = n i ∧ (l i).height = h i ∧ Guide B W (C i) (l i) :=
      fun i => Classical.choose_spec (Classical.choose_spec (ih i)).2
    refine ⟨R,code,.fork R.area l,?_,?_,.fork (code.bounded g.limit)
      (code.perimeter edge) (z.unite code U) (fun i => (k i).2.2)⟩
    · rw [Layout.leaves,(k false).1,(k true).1]
    · rw [Layout.height,(k false).2.1,(k true).2.1]

end Reach.Tape
