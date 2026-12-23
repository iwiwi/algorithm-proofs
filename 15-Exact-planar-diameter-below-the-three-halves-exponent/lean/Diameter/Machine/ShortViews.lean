module

public import Diameter.Machine.ShortTest
public import Diameter.Short.Views
public meta import Diameter.Machine.Emit

@[expose] public section

open Diameter Diameter.Machine Planar.QCircuit

set_option maxHeartbeats 2000000

namespace Diameter.Short

realize_program save
realize_program mismatch
realize_program_with judge by
  intros
  simp
  split <;> simp_all <;> omega
realize_program resolver
realize_program makeView
realize_program_with assemble by
  intros
  simp [Tiny.codes]
  omega
realize_program selectView
realize_program_with allViews by
  intro V v I a n xs
  have p : mapFee xs (fun x => (assemble a n x).work) ≤
      (Meter.gatherAll xs (assemble a n)).work := by
    induction xs <;> simp [Meter.gatherAll,mapFee,Planar.Credit.total] at * <;> omega
  simp
  omega

end Diameter.Short
