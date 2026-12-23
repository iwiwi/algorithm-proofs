module

public import Diameter.Machine.ListHelpers
public meta import Diameter.Machine.Emit

@[expose] public section

open Diameter Diameter.Machine Planar.QCircuit

set_option maxHeartbeats 2000000


/-! List operations with stored search results and cumulative counts. -/

realize_program Diameter.Names.plain
realize_program Diameter.Scatter.build
realize_program Diameter.Runs.name
realize_program Diameter.Strings.ropes
realize_program Diameter.Names.measure
realize_program Diameter.Minima.scan
realize_program Diameter.Minima.table
realize_program Diameter.Cuts.Frame.minima
realize_program Diameter.Cuts.Frame.direct
realize_program Diameter.Range.Axis.query
realize_program Diameter.Range.test
realize_program Diameter.Range.Axis.store
realize_program Diameter.Range.two
realize_program Diameter.Envelope.probe
realize_program Diameter.Envelope.join
realize_program Diameter.Envelope.Plan.distribute
realize_program Diameter.Cuts.endpointKey
realize_program Diameter.Window.prior
realize_program Diameter.Window.start
realize_program Diameter.Window.flat
realize_program Diameter.Window.number
realize_program Diameter.Cuts.Frame.Heavy.minima
realize_program Diameter.Window.mass
realize_program Diameter.Window.bin
realize_program Diameter.Cuts.Frame.Heavy.corrections
realize_program Diameter.Layers.pack
realize_program Diameter.Cluster.fuse
realize_program Diameter.Climb.start
realize_program Diameter.Climb.newLayer
realize_program Diameter.Polygon.survives
realize_program Diameter.Polygon.diagonal
realize_program Diameter.Polygon.tint
realize_program Diameter.Cluster.locate
realize_program Diameter.Tiny.save
realize_program Diameter.Tiny.matrix
realize_program Diameter.Search.SeedArray.build
realize_program Diameter.Search.SeedArray.buildAll
realize_program Diameter.Tiny.input
realize_program Diameter.Numeric.names
realize_program Diameter.Records.harvest
realize_program Diameter.Analysis.sizes
realize_program Planar.QCircuit.Index.weight
realize_program Diameter.Separator.tour
realize_program Diameter.Analysis.initPrice
