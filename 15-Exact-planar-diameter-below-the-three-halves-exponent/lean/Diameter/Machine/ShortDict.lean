module

public import Diameter.Machine.BasicPasses
public import Diameter.Short.Sheet
public meta import Diameter.Machine.Emit

@[expose] public section

open Diameter Diameter.Machine Planar.QCircuit

set_option maxHeartbeats 2000000

namespace Diameter.Short

realize_record Indexing
realize_program_with seekAt by
  intros
  split <;> simp <;> omega
realize_program seek
realize_program_with agrees by
  intros
  split <;> simp <;> omega
realize_program splice
realize_program_with update by
  intros
  simp
  split <;> simp_all <;> omega
realize_rec scan by
  intro X C a ys cost
  cases ys <;> simp [Safe,reserve,Meter.add] <;> omega
realize_program codeAt
realize_program_with sheet by
  intros
  simp
  omega

end Diameter.Short
