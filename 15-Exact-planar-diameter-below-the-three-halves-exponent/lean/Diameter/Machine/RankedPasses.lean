module

public import Diameter.Machine.ComponentPasses
public meta import Diameter.Machine.Emit

@[expose] public section

open Diameter Diameter.Machine Planar.QCircuit

set_option maxHeartbeats 2000000


/-! Probes, ordered selection and terminal matrices. -/

realize_program Diameter.Carve.SizesAt
realize_program Diameter.Separator.breadth
realize_program Diameter.Separator.pivot
realize_program Diameter.Separator.shorten

realize_program_with Trees.build by pay_pass
realize_program_with Tiny.columns by pay_pass
realize_program_with Carve.supply by pay_pass
realize_program_with Separator.solve by pay_pass
