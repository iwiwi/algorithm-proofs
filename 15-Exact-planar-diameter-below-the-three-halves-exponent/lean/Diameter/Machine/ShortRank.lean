module

public import Diameter.Machine.ShortDict
public import Diameter.Short.Implicit
public meta import Diameter.Machine.Emit

@[expose] public section

open Diameter Diameter.Machine Planar.QCircuit

set_option maxHeartbeats 2000000

namespace Diameter.Short

realize_rec addUp by
  intro X f xs cost
  cases xs <;> simp [Safe,reserve] <;> omega
realize_program_with atMost by
  intros
  split <;> simp <;> omega
realize_program rank
realize_program indexLe
realize_program indices
realize_program_with positions by
  intros
  simp [indices,Runs.expand]
  omega
realize_program organize
realize_record View
realize_program instInhabitedView.default
realize_program instInhabitedView
realize_program raw
realize_program point
realize_program offset
realize_program advance
realize_program sumTo

end Diameter.Short
