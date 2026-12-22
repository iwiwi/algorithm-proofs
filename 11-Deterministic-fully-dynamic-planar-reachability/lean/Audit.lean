module
public import Reach

@[expose] public section

/-! Readable type and dependency audit of the online RAM theorem.
The exhaustive declaration checks are generated separately by scripts/axioms.py. -/

#print Reach.Path
#print Reach.Model.Graph
#print Reach.Model.Op
#print Reach.Model.after
#print Reach.Model.answer
#print Reach.Model.undirected
#print Reach.Model.branch
#print Reach.Model.minor
#print Reach.Model.planar
#print Reach.Pairs.Raw
#print Reach.Pairs.Surface
#print Reach.Model.legalMaps
#print Reach.Model.input
#print Reach.Model.command
#print Reach.Model.Ins
#print Reach.Model.applyOp
#print Reach.Model.Run
#print Reach.Model.InSpace
#print Reach.Model.logScale
#print Reach.Model.bound
#print Reach.Model.OnlineAmortized
#print Reach.Model.admissible
#print Reach.Model.execute
#print Reach.Model.accurate
#print Reach.Model.writes
#print Reach.Model.writingTime
#print Reach.Model.allTime
#print Reach.Model.correct_trace
#print Reach.Model.OnlineTraces
#print Reach.Model.ExactPlanarRAM

#check Reach.Wagner.surface_from_planarity
#print axioms Reach.Wagner.surface_from_planarity

#check Reach.Planarity.sphere_allowed
#print axioms Reach.Planarity.sphere_allowed

#check Reach.Planarity.planar_iff_surface
#print axioms Reach.Planarity.planar_iff_surface

#check Reach.Model.legalMaps_iff
#print axioms Reach.Model.legalMaps_iff

#check Reach.DF.Input.correct
#print axioms Reach.DF.Input.correct

#check Reach.DF.make_atlas
#print axioms Reach.DF.make_atlas

#check Reach.Apex.component
#print axioms Reach.Apex.component

#check Reach.Apex.cold_init
#print axioms Reach.Apex.cold_init

#check Reach.Rails.Base.cut_charge
#print axioms Reach.Rails.Base.cut_charge

#check Reach.Rails.border_total
#print axioms Reach.Rails.border_total

#check Reach.Bay.Atlas.clamped
#print axioms Reach.Bay.Atlas.clamped

#check Reach.Bay.make_clamp
#print axioms Reach.Bay.make_clamp

#check Reach.Sweeps.certified
#print axioms Reach.Sweeps.certified

#check Reach.Sweeps.ordinary
#print axioms Reach.Sweeps.ordinary

#check Reach.Sweeps.make_mesh
#print axioms Reach.Sweeps.make_mesh

#check Reach.Weld.updated
#print axioms Reach.Weld.updated

#check Reach.Weld.make_merge
#print axioms Reach.Weld.make_merge

#check Reach.Rails.Base.repair
#print axioms Reach.Rails.Base.repair

#check Reach.Rails.Station.run
#print axioms Reach.Rails.Station.run

#check Reach.Promote.supplement_ok
#print axioms Reach.Promote.supplement_ok

#check Reach.Promote.run
#print axioms Reach.Promote.run

#check Reach.Relay.supply
#print axioms Reach.Relay.supply

#check Reach.Rails.Base.accurate
#print axioms Reach.Rails.Base.accurate

#check Reach.Rails.OpenJob.run
#print axioms Reach.Rails.OpenJob.run

#check Reach.Rails.Correct.advance
#print axioms Reach.Rails.Correct.advance

#check Reach.Rails.Repair.advance
#print axioms Reach.Rails.Repair.advance

#check Reach.Rails.Base.query_exact
#print axioms Reach.Rails.Base.query_exact

#check Reach.Rails.Survey.expose
#print axioms Reach.Rails.Survey.expose

#check Reach.Poll.changed
#print axioms Reach.Poll.changed

#check Reach.Poll.pasted
#print axioms Reach.Poll.pasted

#check Reach.Poll.read_correct
#print axioms Reach.Poll.read_correct

#check Reach.Poll.scale
#print axioms Reach.Poll.scale

#check Reach.Poll.edit_price
#print axioms Reach.Poll.edit_price

#check Reach.Poll.query_price
#print axioms Reach.Poll.query_price

#check Reach.Poll.fixed_cost
#print axioms Reach.Poll.fixed_cost

#check Reach.Poll.transition
#print axioms Reach.Poll.transition

#check Reach.Poll.respond
#print axioms Reach.Poll.respond

#check Reach.Poll.service
#print axioms Reach.Poll.service

#check Reach.Word.Exec.compile
#print axioms Reach.Word.Exec.compile

#check Reach.Word.simulate
#print axioms Reach.Word.simulate

#check Reach.Process.achieved
#print axioms Reach.Process.achieved

#check Reach.Routine.Periodic.compile
#print axioms Reach.Routine.Periodic.compile

#check Reach.Model.Run.unique
#print axioms Reach.Model.Run.unique

#check Reach.Model.Run.preserves
#print axioms Reach.Model.Run.preserves

#check Reach.Model.account
#print axioms Reach.Model.account

#check Reach.Model.unique_trace
#print axioms Reach.Model.unique_trace

#check Reach.Poll.online
#print axioms Reach.Poll.online

#check Reach.Model.verified_sequences
#print axioms Reach.Model.verified_sequences

#check Reach.Model.verified_exponent
#print axioms Reach.Model.verified_exponent

#check Reach.Model.maps_iff_traces
#print axioms Reach.Model.maps_iff_traces

#check Reach.Model.verified_planar
#print axioms Reach.Model.verified_planar

#check Reach.Replay.atlas_eq
#print axioms Reach.Replay.atlas_eq

#check Reach.Replay.paint_eq
#print axioms Reach.Replay.paint_eq

#check Reach.Replay.supplement_eq
#print axioms Reach.Replay.supplement_eq

#check Reach.Replay.shrink_exact
#print axioms Reach.Replay.shrink_exact

#check Reach.Replay.meaning
#print axioms Reach.Replay.meaning

#check Reach.Replay.Holds.same_query
#print axioms Reach.Replay.Holds.same_query

#check Reach.Replay.native_stream
#print axioms Reach.Replay.native_stream
