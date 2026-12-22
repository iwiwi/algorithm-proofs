module
public import Planar.SDescent

@[expose] public section

namespace Planar.SCPU.Pane
open Cell QCircuit QCircuit.Layout RExtension
variable (b : Pane) (r : Nat → Sign b.p.A) (x y v : b.p.V)

theorem keepStep (i : Nat) (d : b.p.D) (h : b.p.A.StepTo (b.c.weight b.w) b.cost v d) :
    b.p.A.StepTo ((b.tower r i).c.weight b.w) (b.tower r i).cost v d := by
  induction i with
  | zero => exact h
  | succ i ih =>
    exact preserves (r i) (b.tower r i).c b.p.G (b.tower r i).model.E (b.tower r (i+1)).model.E ih

theorem keepTree (i : Nat) :
    b.p.A.Directed ((b.tower r i).c.weight b.w) (b.tower r i).cost v (b.model.tree v) := by
  let T := b.model.tree v
  let N := (b.tower r i).model
  have w := b.model.directed v
  have z := N.directed v
  refine ⟨w.root,fun d => ⟨?_,fun h => b.keepStep r v i d ((w.step _).mpr h)⟩⟩
  intro h
  have u := (z.step d).mp h
  have ne : b.p.A.vertex d ≠ T.root := by rw [show T.root = v from w.root,←z.root];exact u.1
  have a := T.up_pick ne
  have q := (z.step _).mp (b.keepStep r v i _ ((w.step _).mpr a))
  exact ⟨ne,Tree.up_unique q u (T.origin _)⟩

theorem keepVia (i : Nat) :
    Via (b.tower r i).cost v x y ↔ Via b.cost v x y :=
  (((b.tower r i).model.E.via_iff (b.keepTree r v i) x y)).trans
    (b.model.E.via_iff (b.model.directed v) _ _).symm

theorem packedMeet (W : Nat) : (b.packed W).meet x y v = b.meet x y v := by
  have q := b.meeting x y v
  have h (a z) : Via (b.packed W).cost v a z ↔ Via b.cost v a z :=
    b.keepVia _ a z v _
  exact (b.packed W).meet_eq _ _ _ _ ⟨⟨(h ..).mpr q.common.1,(h ..).mpr q.common.2⟩,
    fun z a => (h ..).mpr (q.first z ⟨(h ..).mp a.1,(h ..).mp a.2⟩)⟩

end Planar.SCPU.Pane
