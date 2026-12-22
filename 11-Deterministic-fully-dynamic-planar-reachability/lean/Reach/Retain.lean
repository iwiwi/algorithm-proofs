module
public import Reach.MirroredTree

@[expose] public section

/-! Entire clean subtrees are reusable with their exact original
signed arc lists. All contact lists are read in one common orientation. -/
namespace Reach.Tape
open Flux Words Ribbons Contours
variable {E F J K : Type} [DecidableEq F] [DecidableEq K]
    {p : Ends Nat E} {d : Ends F E} {r : Dart E → Dart E} {L : List E}
    {q : Ends Nat J} {c : Ends K J} {s : Dart J → Dart J} {A : List J}
    {R : Panel p d r L} {S : Panel q c s A} {b : Bool} {u : E → J}
namespace Mirror
variable (m : Mirror R S u b)


variable [DecidableEq E] [DecidableEq J] {M : E → Rel Nat} {N : J → Rel Nat} {B W : Nat}

def reuse (h : Archive M B W R) (q : Ends Nat J) (c : Ends K J) (s : Dart J → Dart J)
    (A : List J) (N : J → Rel Nat) (b : Bool) :=
  ∃ (P : Panel q c s A) (k : Archive N B W P), k.layout = h.layout ∧
    k.records = h.records.map (reflect b)

include m in
theorem retain (h : Archive M B W R) (g : Guide B W S h.layout)
    (faces : ∃ w : List K, Universe w)
    (same : ∀ e, R.keep e = true → N (u e) = M e) :
    reuse h q c s A N b := by
  induction h generalizing S with
  | @leaf R t l eq tiny =>
    obtain ⟨z,fit⟩ := m.install faces
    obtain ⟨tab,e⟩ := m.table fit same t
    rw [Archive.layout] at g
    have len : (installed z).edges.length ≤ 3 := g.at_leaf.1
    refine ⟨_,.leaf tab _ rfl len,?_,?_⟩
    · exact congrArg Layout.leaf m.area
    · rw [Archive.records,Archive.records,List.map_cons,List.map_nil,e,m.names_stable fit]
      rfl
  | @fork R C t union kids ih =>
    obtain ⟨z,fit⟩ := m.install faces
    obtain ⟨tab,e⟩ := m.table fit same t
    rw [Archive.layout] at g
    obtain ⟨D,y,l⟩ := g.at_fork
    have sub (i : Bool) : reuse (kids i) q c s A N b := by
      have eq := (l i).root.symm.trans (kids i).layout_area
      exact ih i (m.below union y i eq) (l i) (child_bits union same i)
    let P := fun i => Classical.choose (sub i)
    let children := fun i => Classical.choose (Classical.choose_spec (sub i))
    have cert : ∀ i, (children i).layout = (kids i).layout ∧
        (children i).records = (kids i).records.map (reflect b) :=
      fun i => Classical.choose_spec (Classical.choose_spec (sub i))
    have ar : ∀ i, (P i).area = (D i).area := by
      intro i
      exact ((children i).layout_area.symm.trans (congrArg Layout.area (cert i).1)).trans
        (l i).root
    have join : Union (installed z) P := y.replace rfl ar
    refine ⟨_,.fork tab join children,?_,?_⟩
    · rw [Archive.layout,Archive.layout]
      exact (congrArg (fun a => Layout.fork a _) m.area).trans
        (congrArg (Layout.fork R.area) (funext (fun i => (cert i).1)))
    · rw [Archive.records,Archive.records,List.map_cons,List.map_append,(cert false).2,
        (cert true).2,e,m.names_stable fit]
      rfl

end Mirror
end Reach.Tape
