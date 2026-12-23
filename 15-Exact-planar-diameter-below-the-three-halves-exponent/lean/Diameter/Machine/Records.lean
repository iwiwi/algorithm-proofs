module

public import Diameter.Machine.Library
public meta import Diameter.Machine.Emit

@[expose] public section

open Diameter Diameter.Machine Planar.QCircuit

set_option maxHeartbeats 2000000

/-! Representations used by the graph and array programs. -/

realize_record Diameter.Sizes
realize_record Diameter.Search.Engine
realize_record Diameter.Trees.Faces
realize_record Diameter.Search.Engine.Output
realize_record Diameter.Envelope.Trial
realize_record Diameter.Cuts.Gaps
realize_record Diameter.Cluster.Ports
realize_record Diameter.Envelope.Plan.Request
realize_record Diameter.Opening.Atlas
realize_record Planar.QCircuit.Layout.Region
realize_record Diameter.Instance
realize_record Diameter.Names.Input
realize_record Diameter.Climb.Jump
realize_record Diameter.SignalForest.Plan
realize_record Diameter.Components.Classes
realize_record Planar.QFace.Entry
realize_record Diameter.Numeric.Row
realize_record Diameter.Search.SeedArray.Request
realize_record Diameter.Search.Incidence.Entry
realize_record Diameter.Strings.Access
realize_record Diameter.Opening.Rim
realize_record Diameter.Islands.Coloring
realize_record Diameter.CycleRanks.Chart
realize_record Planar.QCircuit.Layout.Restriction
realize_record Diameter.Islands.SectionAt
realize_record Diameter.Opening.Gallery
realize_record Diameter.Cuts.Table
realize_record Planar.QPiece.Piece.Split
realize_record Diameter.Cuts.Frame.Scale
realize_record Diameter.Envelope.Code
realize_record Diameter.Separator.View
realize_record Diameter.Decor
realize_record Diameter.Grouped.Group
realize_record Diameter.Envelope.Service
realize_record Diameter.Range.Axis
realize_record Planar.QCircuit.Layout.Listing
realize_record Diameter.Cuts.Deck
realize_record Diameter.Tiny.Labels
realize_record Diameter.Padding.Record.Cell
realize_record Diameter.Envelope.Plan
realize_record Diameter.Multiple.Stem
realize_record Diameter.Padding.Coord
realize_record Diameter.Tiny.Data
realize_record Diameter.Separator.Data
realize_record Diameter.Cuts.Frame.Program
realize_record Diameter.Cuts.Frame.Targets
realize_record Diameter.Book
realize_record Diameter.Cluster.Row
realize_record Diameter.Sides.Join
realize_record Diameter.Origin
realize_record Diameter.Decor.Cap
realize_record Diameter.Padding.Bands
realize_record Diameter.Opening.Sites
realize_record Diameter.Cuts
realize_record Diameter.Fan.Strip
realize_record Diameter.Envelope.Dictionary
realize_record Diameter.Envelope.OrderKey
realize_record Diameter.Envelope.Block
realize_record Diameter.Rope.Edit
realize_record Diameter.Search.Memo.Cache
realize_record Diameter.Search.Arc
realize_record Diameter.Triangle
realize_record Diameter.Envelope.Shared
realize_record Diameter.Segment
realize_record Diameter.Masks.Split
realize_record Diameter.OrbitArray.Naming
realize_record Diameter.Multiple.Arc
realize_record Diameter.TimeLine.Span
realize_record Diameter.Search.Memo.Cursor
realize_record Diameter.Columns.Port
realize_record Diameter.Polygon.Ancestors
realize_record Diameter.Cuts.Placement
realize_record Diameter.Names.Sheet
realize_record Diameter.Carve.Grid
realize_record Diameter.Multiple.Index
realize_record Diameter.Cuts.Frame
realize_record Diameter.Multiple.Result
realize_record Diameter.RowPlan.State
realize_record Planar.QPiece.Piece
realize_record Diameter.Patch
realize_record Diameter.Envelope.Row
realize_record Diameter.Cuts.Frame.Heavy
realize_record Diameter.Multiple.Slot
realize_record Diameter.Decor.Choice
realize_record Diameter.RowPlan.Data
realize_record Diameter.Opening.Panel
realize_record Diameter.Envelope.Question
realize_record Diameter.Trees.Books
realize_record Diameter.Search.Memo.Output
realize_record Diameter.Search.Memo.Input
realize_record Diameter.Tiny.Library
realize_record Diameter.Minima.Recipe
realize_record Diameter.Reward

realize_record Diameter.Envelope.SheetRows
realize_record Diameter.Cuts.Split
realize_record Diameter.Cuts.Frame.Inputs
realize_record Diameter.Supply
realize_record Diameter.Envelope.Menu
realize_record Diameter.Opening.Panel.Decorated
realize_record Diameter.Layers.Atlas
realize_record Diameter.Cuts.Frame.Scene
realize_record Diameter.Opening.Packet
realize_record Diameter.Multiple.Instance
realize_record Diameter.Envelope.Slice
realize_record Diameter.Opening.Panel.Grid
realize_record Diameter.Envelope.Plan.Slot
realize_record Diameter.Multiple.Step
realize_record Diameter.Envelope.Choice
realize_record Diameter.Opening.Compact
realize_record Diameter.Envelope.Plan.Cache
realize_record Diameter.Triangulated.Bounded
