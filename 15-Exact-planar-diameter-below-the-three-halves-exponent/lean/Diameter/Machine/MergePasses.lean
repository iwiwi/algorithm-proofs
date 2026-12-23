module

public import Diameter.Machine.ZonePasses
public import Diameter.Machine.Program
public import Diameter.Price.PriceLevel
public meta import Diameter.Machine.Emit

@[expose] public section

open Diameter Diameter.Machine Planar.QCircuit

set_option maxHeartbeats 2000000

/-! The four sizes are constants in the program text. -/

realize_program Price.limits
realize_program Price.pieces
realize_program_with Price.finish by intros; split <;> simp
realize_program_with Price.merge by pay_pass
realize_program Price.stage20
realize_program Price.stage25
realize_program Price.stage28
realize_program Price.stage32
