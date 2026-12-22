module
public import Reach.Division

@[expose] public section

/-! A finite binary family of connected clusters. Internal cluster
geometry depends only on outgoing tree and graph edges. -/
namespace Reach.Tape
open Flux Words Boundary Ribbons
variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
    {p : Ends V E} {d : Ends F E} {L : List E} {r : Dart E → Dart E}
    {j : V → Nat} {a : Signal V} {t : PredV E} {B W N H : Nat}
    {M : E → Rel Nat}

inductive Shape (p : Ends V E) (L : List E) (t : PredV E) (W : Nat) :
    Signal V → Nat → Nat → Prop where
  | leaf {a : Signal V} : (∃ x, a x = true) → induced p L a → uniqueSlots p a →
      Budget (cut p a) W → (L.filter (internal p a)).length ≤ 3 →
      exactGradients p (L.filter (internal p a)) → Shape p L t W a 1 0
  | fork {a : Signal V} {c : Bool → Signal V} {n h : Bool → Nat} : Division p a c → uniqueSlots p a → Budget (cut p a) W →
      sparse p t a → (∀ i, Shape p L t W (c i) (n i) (h i)) →
      Shape p L t W a (n false + n true) (max (h false) (h true)+1)

omit [DecidableEq V] [DecidableEq F] in
theorem Shape.connected (o : Shape p L t W a N H) (all : ∀ e, e ∈ L) : induced p L a := by
  induction o with
  | leaf _ q => exact q
  | fork z _ _ _ _ ih => exact z.together all ih

def Assembled (p : Ends V E) (d : Ends F E) (r : Dart E → Dart E) (L : List E)
    (j : V → Nat) (M : E → Rel Nat) (B W : Nat) (a : Signal V) (N H : Nat) :=
  ∃ R : Panel (relabel p j) d r L, Encodes (p := p) a j R ∧
    ∃ h : Archive M B W R, h.leaves = N ∧ h.height = H

theorem Shape.assemble (o : Shape p L t W a N H) (g : Drawing p d r L j B t)
    (dir : Oriented (relabel p j) M) : Assembled p d r L j M B W a N H := by
  induction o with
  | @leaf a ne q tags bound short acyclic =>
    have flat := gradients_map acyclic g.labels
    obtain ⟨R,z⟩ := fabric g ne q tags (.inr flat)
    obtain ⟨_,_,m⟩ := g.surface
    have small := z.bounded g.limit
    have width := z.perimeter bound
    have tiny : R.edges.length ≤ 3 := by rw [Panel.edges,z.keep]; exact short
    have f : exactGradients (relabel p j) R.edges := by rw [Panel.edges,z.keep]; exact flat
    obtain ⟨tab,_⟩ := Archive.start M dir small width tiny f m.dualConnected
    exact ⟨R,z,.leaf tab R.edges rfl tiny,rfl,rfl⟩
  | @fork a c n h z uniq edge tree child ih =>
    have paths := z.together g.all (fun i => (child i).connected g.all)
    obtain ⟨R,code⟩ := fabric g z.inhabited paths uniq (.inl tree)
    unfold Assembled at ih
    let C := fun i => Classical.choose (ih i)
    have U : ∀ i, Encodes (p := p) (c i) j (C i) := fun i => (Classical.choose_spec (ih i)).1
    have K : ∀ i, ∃ kid : Archive M B W (C i), kid.leaves = n i ∧ kid.height = h i :=
      fun i => (Classical.choose_spec (ih i)).2
    let kids := fun i => Classical.choose (K i)
    have k : ∀ i, (kids i).leaves = n i ∧ (kids i).height = h i :=
      fun i => Classical.choose_spec (K i)
    have join := z.unite code U
    obtain ⟨tab,height,_⟩ := Archive.install dir (code.bounded g.limit)
      (code.perimeter edge) join kids
    refine ⟨R,code,.fork tab join kids,?_,?_⟩
    · rw [Archive.leaves,(k false).1,(k true).1]
    · rw [height,(k false).2,(k true).2]

end Reach.Tape
