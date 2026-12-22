module

import DynamicLIS.RamObserve
import Solution

#print DynamicLIS.Exact
#print DynamicLIS.Edit
#print DynamicLIS.Edit.legal
#print DynamicLIS.Edit.apply
#print DynamicLIS.logFactor
#print DynamicLIS.Square.limit
#print DynamicLIS.Square.depth
#print DynamicLIS.Square.Dual.Scale
#print DynamicLIS.Square.Dual.preparation
#print DynamicLIS.Square.Dual.allowance
#print DynamicLIS.Square.Dual.arena
#print DynamicLIS.Machine.Ref
#print DynamicLIS.Machine.Op.register
#print DynamicLIS.Machine.Op.regPair
#print DynamicLIS.Machine.Sized
#print DynamicLIS.Machine.Clean
#print DynamicLIS.Square.Dual.program
#print DynamicLIS.Square.RAM.Instruction
#print DynamicLIS.Square.RAM.Layout
#print DynamicLIS.Square.RAM.Layout.valid
#print DynamicLIS.Square.RAM.Processor.step
#print DynamicLIS.Square.RAM.Buffer
#print DynamicLIS.Square.RAM.Buffer.read
#print DynamicLIS.Square.RAM.Buffer.push
#print DynamicLIS.Square.RAM.Storage.report
#print DynamicLIS.Square.RAM.Engine
#print DynamicLIS.Square.RAM.Engine.init
#print DynamicLIS.Square.RAM.Engine.step
#print DynamicLIS.Square.RAM.Engine.runFor
#print DynamicLIS.Square.RAM.Engine.complete
#print DynamicLIS.Square.RAM.Engine.dataWords
#print DynamicLIS.Square.RAM.Engine.words
#print DynamicLIS.Square.RAM.nearLinear
#print DynamicLIS.Square.RAM.squareRoot
#print DynamicLIS.Square.RAM.peakWords
#print DynamicLIS.Square.RAM.AllWords
#print DynamicLIS.Square.RAM.Ready
#print DynamicLIS.Square.RAM.Permitted
#print DynamicLIS.Square.RAM.Audited
#print DynamicLIS.Square.RAM.Reply
#print DynamicLIS.Square.RAM.Costed
#print DynamicLIS.Square.RAM.Resident
#print DynamicLIS.Square.RAM.Policy
#print DynamicLIS.Square.RAM.Against
#print DynamicLIS.Square.RAM.FullyDynamic
#print DynamicLIS.Square.RAM.peak
#print DynamicLIS.Square.RAM.Engine.guarded
#print DynamicLIS.Square.RAM.Engine.active
#print DynamicLIS.Square.RAM.Within
#print DynamicLIS.Square.RAM.Execution
#print DynamicLIS.Square.RAM.Reached
#print DynamicLIS.Square.RAM.Play
#print DynamicLIS.Square.RAM.Guarantee

#check DynamicLIS.exact_tails
#print axioms DynamicLIS.exact_tails
#check DynamicLIS.Machine.Runs.flight
#print axioms DynamicLIS.Machine.Runs.flight
#check DynamicLIS.Square.make_ok
#print axioms DynamicLIS.Square.make_ok
#check DynamicLIS.Square.pass_run
#print axioms DynamicLIS.Square.pass_run
#check DynamicLIS.Square.start_ok
#print axioms DynamicLIS.Square.start_ok
#check DynamicLIS.Square.round_ok
#print axioms DynamicLIS.Square.round_ok
#check DynamicLIS.Square.Dual.Real.correct
#print axioms DynamicLIS.Square.Dual.Real.correct
#check DynamicLIS.Square.Dual.Real.advance
#print axioms DynamicLIS.Square.Dual.Real.advance
#check DynamicLIS.Square.Dual.Scale.initialize
#print axioms DynamicLIS.Square.Dual.Scale.initialize
#check DynamicLIS.Square.Dual.preparation_poly
#print axioms DynamicLIS.Square.Dual.preparation_poly
#check DynamicLIS.Square.Dual.allowance_poly
#print axioms DynamicLIS.Square.Dual.allowance_poly
#check DynamicLIS.Square.Dual.Scale.update
#print axioms DynamicLIS.Square.Dual.Scale.update
#check DynamicLIS.Square.Dual.Scale.prep
#print axioms DynamicLIS.Square.Dual.Scale.prep
#check DynamicLIS.Square.Dual.Scale.limit_bound
#print axioms DynamicLIS.Square.Dual.Scale.limit_bound
#check DynamicLIS.Square.Dual.Scale.upper
#print axioms DynamicLIS.Square.Dual.Scale.upper
#check DynamicLIS.Square.RAM.view_tick
#print axioms DynamicLIS.Square.RAM.view_tick
#check DynamicLIS.Square.RAM.Reserved.after
#print axioms DynamicLIS.Square.RAM.Reserved.after
#check DynamicLIS.Square.RAM.Run.mirror
#print axioms DynamicLIS.Square.RAM.Run.mirror
#check DynamicLIS.Square.RAM.Run.fast_timed
#print axioms DynamicLIS.Square.RAM.Run.fast_timed
#check DynamicLIS.Square.RAM.fastLink_eq
#print axioms DynamicLIS.Square.RAM.fastLink_eq
#check DynamicLIS.Square.RAM.Ready.access
#print axioms DynamicLIS.Square.RAM.Ready.access
#check DynamicLIS.Square.RAM.Finishes.output
#print axioms DynamicLIS.Square.RAM.Finishes.output
#check DynamicLIS.Square.RAM.Finishes.access
#print axioms DynamicLIS.Square.RAM.Finishes.access
#check DynamicLIS.Square.RAM.PackedDevice.follows
#print axioms DynamicLIS.Square.RAM.PackedDevice.follows
#check DynamicLIS.Square.RAM.startup_trail
#print axioms DynamicLIS.Square.RAM.startup_trail
#check DynamicLIS.Square.RAM.dynamic_lis
#print axioms DynamicLIS.Square.RAM.dynamic_lis
#check DynamicLIS.Square.RAM.adaptive_dynamic_lis
#print axioms DynamicLIS.Square.RAM.adaptive_dynamic_lis
#check DynamicLIS.Square.RAM.rom_ok
#print axioms DynamicLIS.Square.RAM.rom_ok
#check DynamicLIS.Square.RAM.link_valid
#print axioms DynamicLIS.Square.RAM.link_valid
#check DynamicLIS.Square.RAM.Ready.numeric
#print axioms DynamicLIS.Square.RAM.Ready.numeric
#check DynamicLIS.Square.RAM.Trail.lower
#print axioms DynamicLIS.Square.RAM.Trail.lower
#check DynamicLIS.Square.RAM.Device.lower_peak
#print axioms DynamicLIS.Square.RAM.Device.lower_peak
#check DynamicLIS.Square.RAM.Checked.lower
#print axioms DynamicLIS.Square.RAM.Checked.lower
#check DynamicLIS.Square.RAM.Online.realize
#print axioms DynamicLIS.Square.RAM.Online.realize
#check DynamicLIS.Square.RAM.exact_dynamic_lis
#print axioms DynamicLIS.Square.RAM.exact_dynamic_lis
#check DynamicLIS.Square.RAM.compiled_dynamic_lis
#print axioms DynamicLIS.Square.RAM.compiled_dynamic_lis
#check DynamicLIS.Square.RAM.Stage.guards
#print axioms DynamicLIS.Square.RAM.Stage.guards
#check DynamicLIS.Square.RAM.Stage.active_eq
#print axioms DynamicLIS.Square.RAM.Stage.active_eq
#check DynamicLIS.Square.RAM.peak_link
#print axioms DynamicLIS.Square.RAM.peak_link
#check DynamicLIS.Square.RAM.Audited.numeric
#print axioms DynamicLIS.Square.RAM.Audited.numeric
#check DynamicLIS.Square.RAM.Costed.numeric
#print axioms DynamicLIS.Square.RAM.Costed.numeric
#check DynamicLIS.Square.RAM.Against.play
#print axioms DynamicLIS.Square.RAM.Against.play
#check DynamicLIS.Square.RAM.Reached.resident
#print axioms DynamicLIS.Square.RAM.Reached.resident
#check DynamicLIS.Square.RAM.FullyDynamic.guarantee
#print axioms DynamicLIS.Square.RAM.FullyDynamic.guarantee
#check DynamicLIS.Square.RAM.uniform_dynamic_lis
#print axioms DynamicLIS.Square.RAM.uniform_dynamic_lis
