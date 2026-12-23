module

public import Diameter.Machine.PanelPasses
public meta import Diameter.Machine.Emit

@[expose] public section

open Diameter Diameter.Machine Planar.QCircuit

set_option maxHeartbeats 2000000


/-! Recursions and first-level assembly over a separator layer. -/

realize_program Diameter.Opening.Panel.script
realize_program Diameter.Polygon.diagram
realize_program Diameter.Trees.query
realize_program Diameter.Layers.query
realize_program Diameter.Carve.Grid.patch
realize_program Diameter.Carve.child
realize_program Diameter.Components.weigh
realize_program Diameter.Separator.clusters
realize_program Diameter.Components.group
realize_program Diameter.Separator.fill
realize_program Diameter.Separator.trim
realize_program Diameter.Start.start

realize_rec RowPlan.visit by
  intro V n I a b k x U
  pay_cases x

realize_rec Cluster.contract by
  intro D F inst P x ys U
  pay_cases x

realize_rec Cluster.compress by
  intro D F inst P x ys U
  pay_cases x

realize_rec Search.Memo.batch by
  intro fixed n h x z U
  pay_cases x

realize_rec Masks.convert by
  intro D F K x l r rows jobs U
  cases x
  · simp [Safe,Masks.clip]
  simp only
  split <;> simp [Safe,reserve,Meter.add,Nat.mul_add] <;> omega

def Diameter.Carve.maxSize.machineCost {X Y : Type} {G : Layout X Y}
    (g : Carve.Layer G) := g.length+1

realize_rec Carve.maxSize by
  intro X Y G x U
  cases x <;> simp [Safe,reserve,Carve.maxSize.machineCost]

realize_program_with Cofacial.build by pay_pass
realize_program_with Islands.color by pay_pass
realize_program_with Tiny.make by
  intro X Y A o u k
  have a := List.length_filter_le (fun x => u.s.port x) u.p.G.darts.list
  have b := List.length_filterMap_le (Tiny.original o u) u.p.G.vertices.list
  simp [Index.length,Tiny.vertices] at *
  omega
realize_program_with Opening.Compact.leaves by
  intro X Y F G v face n k N o q I bonus i ds
  split
  · induction ds <;> simp [Meter.add,Wide.gather,mapFee] at * <;> omega
  simp
realize_program_with Envelope.Plan.handle by
  intro a s r js ms k
  cases h : (List.range a.ids).find? (a.applies ms k) <;> simp <;> omega
realize_program_with Separator.classify by
  intros
  simp [Meter.add,Index.length,Planar.Credit.total.machineCost]
  split <;> (try simp [Meter.unit]) <;> omega
realize_program_with Separator.test by pay_pass
