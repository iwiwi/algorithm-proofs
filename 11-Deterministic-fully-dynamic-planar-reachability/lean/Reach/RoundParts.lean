module
public import Reach.RoundTower

@[expose] public section

/-! The actual identifiers name connected regions. A region has at most two outgoing tree edges unless it is a singleton. -/
namespace Reach.Bracket
open Flux Tape Thirds Pairs Alg
variable {V E : Type} {p : Ends V E} {r : Dart E → Dart E} {u : E → Nat} {v : V → Nat}
  {j : Dart E → Nat} {S : Foil.Sheet} {T : Foil.Tags} {L : List E} {U : List V}
  {B C : V → VertexTree V} {N M : Tree Nat} {x y z : V} {e b : E} {m : PredV E} {k i n : Nat}

def atNode (v : V → Nat) (S : Foil.Sheet) (T : Foil.Tags) (k : Nat) (x : V) :=
  region v S T k (idAt v S T k x)

theorem node_iff : atNode v S T k x y = true ↔ idAt v S T k y = idAt v S T k x :=
  decide_eq_true_iff

variable [DecidableEq V]
theorem Stage.same (h : Stage p r u v j S T L B (layer S T k) k) (x : V) :
    atNode v S T k x = cell B x := by
  funext y
  apply Bool.eq_iff_iff.mpr
  rw [node_iff,eq_comm,h.parts.mark]
  exact h.key.ids x y

namespace Tower
variable (d : Tower p r u v j S T L U)
include d

theorem paths (k : Nat) (x : V) : Pairs.span p L (atNode v S T k x) := by
  obtain ⟨B,h,_⟩ := d.stage k
  rw [h.same]
  exact h.parts.conn x

theorem shape (k : Nat) (x : V) :
    atNode v S T k x = unit x ∨ sparse p (member L) (atNode v S T k x) := by
  obtain ⟨B,h,_⟩ := d.stage k
  rw [h.same,cell]
  have a := h.parts.valid x
  have q : (B x).set x = true := h.parts.inside x
  cases g : B x with
  | leaf w =>
    rw [g,VertexTree.set,unit] at q
    exact .inl (by rw [VertexTree.set,of_decide_eq_true q])
  | fork c t =>
    rw [g,VertexTree.valid] at a
    exact .inr a.2.1

theorem few (k : Nat) (x : V) :
    Budget (fun e => e ∈ L ∧ Boundary.cut p (atNode v S T k x) e) 3 := by
  obtain ⟨B,h,_⟩ := d.stage k
  rw [h.same]
  exact ⟨exits p L B x,h.parts.bounded d.pool.once d.pool.sub x,
    fun _ w => (in_exits h.parts).mpr w⟩

theorem child (k : Nat) (x y : V) (h : atNode v S T k x y = true) :
    atNode v S T (k+1) x y = true :=
  node_iff.mpr (d.coarser (node_iff.mp h))

theorem split (k : Nat) (x : V) :
    atNode v S T (k+1) x = atNode v S T k x ∨
    ∃ y : Bool → V, Division p (atNode v S T (k+1) x) (fun b => atNode v S T k (y b)) := by
  obtain ⟨B,h,_⟩ := d.stage k
  obtain ⟨m,a,w⟩ := h.tick d.complete
  rw [w.same,h.same,cell]
  rcases choices a.toMatching x with ⟨_,q⟩|⟨e,l,_,q⟩ <;> rw [q]
  · exact .inl rfl
  refine .inr ⟨fun b => if b then (p e).2 else (p e).1,?_⟩
  have b := pair_valid h.parts (a.good _ l).1 (.inl rfl) (a.good _ l).2
  rw [Pairs.pair,VertexTree.valid] at b
  have eq : (fun b : Bool => atNode v S T k (if b then (p e).2 else (p e).1)) =
      (fun b : Bool => VertexTree.set (if b then B (p e).2 else B (p e).1)) := by
    funext i; rw [h.same]; cases i <;> rfl
  rw [eq]
  exact b.1
end Tower

end Reach.Bracket
