module

public import Diameter.Machine.ShortRank
public import Diameter.Short.OneSided
public meta import Diameter.Machine.Emit

@[expose] public section

open Diameter Diameter.Machine Planar.QCircuit

set_option maxHeartbeats 2000000

namespace Diameter.Short

realize_program deviation
realize_program_with stroke by
  intros
  simp
  omega
realize_program mark
realize_program stamp
realize_program lower
realize_program support
realize_program same

end Diameter.Short
