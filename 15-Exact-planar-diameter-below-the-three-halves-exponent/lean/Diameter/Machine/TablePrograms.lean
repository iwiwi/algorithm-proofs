module

public import Diameter.Machine.PassPrices
public meta import Diameter.Machine.Emit

@[expose] public section

open Diameter Diameter.Machine Planar.QCircuit

set_option maxHeartbeats 2000000


/-! Composition of table building, row scoring and strip subroutines. -/

realize_program Diameter.Opening.Packet.edges
realize_program Diameter.Opening.Live.vertices
realize_program Diameter.Multiple.distances
realize_program Diameter.Multiple.endpoint
realize_program Diameter.Multiple.pass
realize_program Diameter.Multiple.finish
realize_program Diameter.Opening.Sites.make
realize_program Diameter.Islands.select
realize_program Diameter.Opening.Rim.make
realize_program Diameter.Opening.outside
realize_program Diameter.Tiny.Data.maximum
realize_program Diameter.Labels.earlier
realize_program Diameter.Labels.test
realize_program Diameter.Labels.build
realize_program Diameter.Labels.get
realize_program Diameter.Tiny.Data.entry
realize_program Diameter.Tiny.Data.packed
realize_program Diameter.Tiny.Data.exception
realize_program Diameter.Tiny.Data.exceptions
realize_program_with Tiny.Data.lookupLabel by
  intro V U s bonus p r src x
  cases r <;> simp <;> omega
realize_program Diameter.Tiny.Data.answers
realize_program Diameter.Tiny.Data.issue
realize_program Diameter.Cuts.Frame.subdivide
realize_program Diameter.Cuts.Frame.refineAll
realize_program Diameter.Names.combine
realize_program Diameter.Names.ropeInput
realize_program Diameter.Opening.Panel.localNames
realize_program Diameter.Probe.edits
realize_program Diameter.Rope.stitch
realize_program Diameter.Cuts.Frame.ordered
realize_program Diameter.Cuts.Frame.Scene.gaps
realize_program Diameter.Envelope.Shared.t
realize_program Diameter.Envelope.Shared.labeled
realize_program Diameter.Envelope.Shared.r
realize_program Diameter.Envelope.Row.compare
realize_program Diameter.Envelope.Shared.menu
realize_program Diameter.Cuts.freq
realize_program Diameter.Cuts.Frame.Heavy.plan
realize_program Diameter.Cuts.Frame.Heavy.homeTable
realize_program Diameter.Cuts.Frame.Heavy.build
realize_program Diameter.Opening.Panel.putRing
realize_program Diameter.Polygon.signed
realize_program Diameter.Polygon.triangle
realize_program Diameter.Polygon.primalAt
realize_program Diameter.Opening.Panel.targets
realize_program Diameter.Cuts.split
realize_program Diameter.Opening.Panel.grid
realize_program Diameter.Tiny.library
realize_program Diameter.Decor.cap
realize_program Diameter.Separator.cold
realize_program Diameter.Separator.horizontal
realize_program Diameter.Decor.ballots
realize_program Diameter.Padding.Record.build
realize_program Diameter.Padding.Boundary.equip
