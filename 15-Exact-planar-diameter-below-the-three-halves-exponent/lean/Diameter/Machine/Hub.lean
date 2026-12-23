module

public import Diameter.Machine.Phase
public import Diameter.Hub.Full
public meta import Diameter.Machine.Emit

@[expose] public section

open Diameter Diameter.Machine Planar.QCircuit

set_option maxHeartbeats 370000

/-!
# Compiling the parallel search
-/

namespace Diameter.Hub

realize_program bucket
realize_program floorAt
realize_program right
realize_program choose
realize_program fill
realize_program save
realize_program step
realize_program keep
realize_program bottom
realize_program mirror
realize_program toward
realize_program_with vectors by intros; simp <;> omega

open Analysis Multiple Signed Price Average

variable {n : Nat}

def collect (fetch : Nat → Meter (Array Int)) (act : Array Int → Meter (Fin n → Int)) :=
  let u := fetch 0
  let v := act u.out
  (result (Index.fin n) (fun _ => 0) v).add (u.work+12)

realize_program_with collect by intros; simp [Meter.add,Signed.result]; omega

def useBoth {X Y Z : Type} (left : Nat → Meter X) (right : Nat → Meter Y)
    (act : X → Y → Meter Z) : Meter Z :=
  let a := left 0
  let b := right 0
  (act a.out b.out).add (a.work+b.work+11)

realize_program_with useBoth by pay_pass

end Diameter.Hub
