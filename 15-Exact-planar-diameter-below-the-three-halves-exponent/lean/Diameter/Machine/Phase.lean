module

public import Diameter.Machine.RunSigned
public import Diameter.Phase.Driver
public meta import Diameter.Machine.Emit

@[expose] public section

open Diameter Diameter.Machine Planar.QCircuit

set_option maxHeartbeats 320000

/-! Calculating the five labels and undoing the change of scales. -/

namespace Diameter.Phase

realize_program coarse
realize_program fine
realize_program color
realize_program choose
realize_program boost
realize_program readout
realize_program size
realize_program mask
realize_program colored
realize_program decode
realize_program five
realize_program rescale
realize_program transform
realize_program_with batch by pay_pass

open Analysis Multiple Signed Price Average

variable {X Y F : Type} {A : Layout X Y} {face : Y → F} {n h f W : Nat}
    (S : A.Sphere face n h f) (ok : A.Loopless) (d : Y)
    (z : enough n) (small : W^wider ≤ n) (sparse : h ≤ 6*n)

def inner (q : Y → Nat) (r : Reward X) (g : Nat) :=
  Divide.compute S ok d z small sparse (rescale r g) (shrinkBy q g)

def prep (q : Y → Nat) (r : Reward X) : Meter (X → Int) :=
  let g := period S.darts q (width n)
  let a := inner S ok d z small sparse q r g.out
  ⟨a.out,g.work+7+a.work⟩

theorem prep_eq (q : Y → Nat) (r : Reward X) :
    prep S ok d z small sparse q r = optimize S ok d z small sparse q r := rfl

realize_program inner
realize_program_with prep by pay_pass
realize_as optimize by prep using prep_eq

def after (P b : Int) (p : X → Int) (v : Y → Nat) (H : X → Int) :=
  batch n P b H (fun j => optimize S ok d z small sparse v (colored n P b p H j))

def passes (P b : Int) (p : X → Int) (u v : Y → Nat) : Meter (X → Int) :=
  let f := optimize S ok d z small sparse u (Reward.units (fun y => -p y))
  let g := after S ok d z small sparse P b p v f.out
  ⟨g.out,f.work+5+g.work⟩

theorem passes_eq (P b : Int) (p : X → Int) (u v : Y → Nat) :
    passes S ok d z small sparse P b p u v = table S ok d z small sparse P b p u v := rfl

realize_program after
realize_program_with passes by pay_pass
realize_as table by passes using passes_eq

def hold (takeTable : Nat → Meter (Array Int)) (solve : Array Int → Meter (X → Int)) :
    Meter (X → Int) :=
  let z := takeTable 0
  let t := solve z.out
  ⟨t.out,z.work+11+t.work⟩

realize_program_with hold by pay_pass

def complete (P b : Int) (w : Y → Int) (p : X → Int) :=
  hold (fun _ => Average.recover S ok d z sparse W small w p)
    (fun a =>
      let q := data S.darts a
      table S ok d z small sparse P b p
        (transform coarse P b q) (transform fine P b q))

theorem complete_eq (P b : Int) (w : Y → Int) (p : X → Int) :
    complete S ok d z small sparse P b w p = fixed S ok d z small sparse P b w p := rfl

realize_program complete
realize_as fixed by complete using complete_eq

end Diameter.Phase
