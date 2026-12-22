module
public import Reach.PhaseMap
public import Reach.RepairScale

@[expose] public section

/-! A concrete binary hierarchy on the vertices of the subcubic
support. Its image on real, stable, physical identifiers has exactly
the same tree, even if those identifiers are not consecutive. -/
namespace Reach.Thirds
open Flux Tape
variable {V E : Type} {p : Ends V E} {t : PredV E} {a : Signal V}
    {n h : Nat} {j : Point V E → Nat}

inductive VertexTree (V : Type) where
  | leaf (v : V)
  | fork (a : Signal V) (child : Bool → VertexTree V)

namespace VertexTree
variable [DecidableEq V]
def set : VertexTree V → Signal V
  | .leaf v => unit v
  | .fork a _ => a

def height : VertexTree V → Nat
  | .leaf _ => 0
  | .fork _ c => max (height (c false)) (height (c true)) + 1

def valid (p : Ends V E) (t : PredV E) : VertexTree V → Prop
  | .leaf _ => True
  | .fork a c =>
    Division p a (fun i => set (c i)) ∧ sparse p t a ∧ ∀ i, valid p t (c i)

open Classical in
noncomputable def labels (p : Ends V E) (j : Point V E → Nat) (a : Signal V) : Signal Nat :=
  fun y => decide (∃ x, j x = y ∧ area p a x = true)

noncomputable def expand (p : Ends V E) (j : Point V E → Nat) : VertexTree V → Layout
  | .leaf v => .leaf (labels p j (unit v))
  | .fork a c => .fork (labels p j a) (fun i => expand p j (c i))

theorem root (v : VertexTree V) : (v.expand p j).area = labels p j v.set := by cases v <;> rfl
theorem depth (v : VertexTree V) : (v.expand p j).height = v.height := by
  induction v with
  | leaf => rfl
  | fork _ _ ih => rw [expand,Layout.height,ih,ih,height]

theorem size {U : List V} (u : Universe U) (v : VertexTree V) (g : v.valid p t) :
    (v.expand p j).leaves = (U.filter v.set).length := by
  induction v with
  | leaf v =>
    rw [set,single_size u.unique,ite_eq_left (u.all _)]
    rfl
  | fork a c ih =>
    rw [valid] at g
    rw [expand,Layout.leaves,ih false (g.2.2 false),ih true (g.2.2 true),set,
      Thirds.partition g.1]

omit [DecidableEq V] in
theorem exact_area {F : Type} [DecidableEq F] {d : Ends F (Rail E)} {r L}
    {R : Panel (relabel (ends p) j) d r L} (h : Encodes (p := ends p) (area p a) j R) :
    R.area = labels p j a := by
  classical
  funext y
  apply Bool.eq_iff_iff.mpr
  rw [labels,decide_eq_true_eq]
  exact ⟨fun u => by
    obtain ⟨x,rfl⟩ := h.back y u
    exact ⟨x,rfl,(h.tag x).symm.trans u⟩,
    fun ⟨x,e,z⟩ => by rw [← e,h.tag,z]⟩

end VertexTree

theorem Clusters.concrete [DecidableEq V] (d : Clusters p t a n h) :
    ∃ v : VertexTree V, v.set = a ∧ v.height = h ∧ v.valid p t := by
  induction d with
  | leaf v => exact ⟨.leaf v,rfl,rfl,True.intro⟩
  | @fork a c n h z k _ ih =>
    let child := fun i => Classical.choose (ih i)
    have ok (i) : (child i).set = c i ∧ (child i).height = h i ∧ (child i).valid p t :=
      Classical.choose_spec (ih i)
    refine ⟨.fork a child,rfl,?_,?_⟩
    · rw [VertexTree.height,(ok false).2.1,(ok true).2.1]
    · rw [VertexTree.valid,show (fun i => (child i).set) = c from funext (fun i => (ok i).1)]
      exact ⟨z,k,fun i => (ok i).2.2⟩

end Reach.Thirds
