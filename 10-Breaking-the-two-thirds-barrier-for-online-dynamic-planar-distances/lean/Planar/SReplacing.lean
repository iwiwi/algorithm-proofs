module
public import Planar.SServing

@[expose] public section

noncomputable section
namespace Planar.SCPU.Ctx
open Cell QCircuit QPiece Credit Target
open scoped Classical
variable {D E W : Nat} {I : Type} {G : Ctx I} {a : I → Problem D E}
    {w : ∀ i, Weights (a i).m} {j : ∀ i, (a i).J} {r : ∀ i, Assignment W (a i)}

theorem Planned.launch (b : G.Planned a W) (v : ∀ i, (a i).legal (w i))
    (m : G.ChildID a j) (k : G.Tariffs (s:=fun i => (a i).site) (fun i => (a i).prices (w i))) :
    G.Paid (fun i => (((a i).first W (w i) (v i)).child (j i)).save)
      (fun i => (a i).z^17) :=
  @Equipped.fresh I G W (fun i => (a i).tile W (j i)) (fun i => (a i).localPrice (w i) (j i))
    (b.tile (j:=j) m) (@Links.sub I G (fun i => (a i).site) (fun i => (a i).branch) W j
      (fun i => (a i).prices (w i)) b.links b.scene k m)

theorem Planned.first (b : G.Planned a W) (v : ∀ i, (a i).legal (w i))
    (k : G.Fast (fun i => (a i).site.raw ((a i).prices (w i)))) :
    G.Paid (fun i => ((a i).first W (w i) (v i)).data)
      (fun i => (a i).z^24) := by
  have c := @Scene.tariffs I G (fun i => (a i).site) W (fun i => (a i).prices (w i)) b.scene
    (fun i => (a i).bounded (w:=w i) (v i)) k
  have h := b.links.children
  have d := @Planned.launch D E W _ _ (fun l : Item (A:=fun i => (a i).J) (fun i => (a i).branch.children) => a l.i) (fun l => w l.i) (fun l => l.x) (b.pull h.access)
    (fun l => v l.i) h.code (c.pull h.access)
  exact (b.data.paid _).pair (b.size.unit.times (u:=17) b.tiles h
    (fun i j => (((a i).first W (w i) (v i)).child j).save) d)

structure Replacing (G : Ctx I) {D E W} {a : I → Problem D E}
    (r : ∀ i, Assignment W (a i)) : Prop where
  serving : G.Serving (a:=a) (fun i => (r i).old)
  edge : G.Idx (fun i => (r i).e.val)
  val : G.Idx (fun i => (r i).v)

theorem Replacing.wire (b : G.Replacing r) :
    G.Idx (fun i => (a i).site.dart (r i).dart) :=
  b.serving.plan.wire (e:=fun i => (r i).e) b.edge

theorem Replacing.owner (b : G.Replacing r) : G.ChildID a (fun i => (r i).owner) :=
  b.serving.plan.links.owner (e:=fun i => (r i).dart) (Access.refl G) b.wire

theorem Replacing.task (b : G.Replacing r) :
    G.Changing (t:=fun i => (a i).tile W (r i).owner) (fun i => (r i).task) :=
  ⟨b.serving.child (j:=fun i => (r i).owner) b.owner,
    b.wire.same (fun i => ((a i).branch.site W (r i).dart).symm),b.val⟩

theorem Replacing.bill (b : G.Replacing r) :
    G.Bound (fun i => (r i).bill) (fun i => (a i).z^15) := b.task.bill
theorem Replacing.work (b : G.Replacing r) :
    G.Bound (fun i => (r i).work) (fun i => (a i).z^17) := b.task.work

theorem Replacing.run (b : G.Replacing r) :
    G.Paid (fun i => (r i).next.data) (fun i => (r i).work) := by
  apply b.task.next.finish
  exact (b.serving.plan.data.ext _).pair (((b.serving.data.right.ext _).put
    (Idx.ext b.owner _) (localVal ..)).same (fun i => (r i).set))

end Planar.SCPU.Ctx
