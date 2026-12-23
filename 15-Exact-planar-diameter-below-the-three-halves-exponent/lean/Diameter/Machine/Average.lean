module

public import Diameter.Machine.Chains
public import Diameter.Average.Full
public meta import Diameter.Machine.Emit

@[expose] public section

open Diameter Diameter.Machine Planar.QCircuit

set_option maxHeartbeats 2000000

/-! Recovering an unsupplied common distance unit with Euclid's algorithm. -/

namespace Diameter.Average

realize_rec euclid by
  intro k a b U
  cases k
  · simp [Safe]
  simp only
  split
  · simp [Safe]
  split <;> simp [Safe,reserve,Meter.add] <;> omega

realize_rec combine by
  intro Y q k ys U
  cases ys <;> simp [Safe,reserve,Meter.add] <;> omega

realize_program_with period by pay_pass
realize_program shrinkBy
realize_program universal
realize_program data
realize_program recover
realize_program scaled
open Analysis Multiple Signed Price

variable {X Y F : Type} {A : Layout X Y} {face : Y → F} {n h f W k M s : Nat}
    {w : Y → Int} {H : Graph X} {δ : X → X → Int} {p : X → Int} {o : X}
    {q : Y → Nat}
variable (S : A.Sphere face n h f) (ok : A.Loopless) (d : Y)
    (b : enough n) (small : W^wider ≤ n) (sparse : h ≤ 6*n)
def onePass (p : X → Int) (q : Y → Nat) : Meter (X → Int) :=
  let t := period S.darts q (width n)
  let u := scaled S ok d b small sparse p t.out q
  ⟨u.out,t.work+3+u.work⟩

def withTable (takeTable : Nat → Meter (Array Int)) (solve : Array Int → Meter (X → Int)) :
    Meter (X → Int) :=
  let z := takeTable 0
  let t := solve z.out
  ⟨t.out,z.work+5+t.work⟩

def finalPass (w : Y → Int) (p : X → Int) : Meter (X → Int) :=
  withTable (fun _ => recover S ok d b sparse W small w p)
    (fun a => single S ok d b small sparse p (data S.darts a))

theorem single_eq (p : X → Int) (q : Y → Nat) :
    onePass S ok d b small sparse p q = single S ok d b small sparse p q := rfl
theorem fixed_eq (w : Y → Int) (p : X → Int) :
    finalPass S ok d b small sparse w p = fixed S ok d b small sparse w p := rfl

realize_program_with onePass by pay_pass
realize_as single by onePass using single_eq
realize_program_with withTable by pay_pass
realize_program finalPass
realize_as fixed by finalPass using fixed_eq
realize_program Signed.changeCost
realize_program_with origin by
  intros
  simp [Direct.arcs,Index.length]
  omega
end Diameter.Average

namespace Diameter.Average
open Analysis Multiple Signed Price

variable {Y F : Type} {n h f W M : Nat} {A : Layout (Fin n) Y} {face : Y → F}
    {w : Y → Int} {H : Graph (Fin n)} {a : Array Int}
    (S : A.Sphere face n h f) (ok : A.Loopless) (d : Y)
    (b : enough n) (small : W^wider ≤ n) (sparse : h ≤ 6*n)

def assemble (a : Meter (Fin n → Int)) (q : Meter (Fin n → Int)) :=
  (result (Index.fin n) a.out q).add (a.work+4)

def explicitReport (w : Y → Int) (a : Array Int) :=
  let v := origin A S.vertices S.darts (A.vertex d) w (Slots.atKey S.vertices a) (width n)
  assemble v (fixed S ok d b small sparse w v.out)

theorem report_eq (w : Y → Int) (a : Array Int) :
    explicitReport S ok d b small sparse w a = report S ok d b small sparse w a := rfl

realize_program assemble
realize_program_with explicitReport by
  intros
  simp [assemble,Signed.result,Meter.add]
  omega
realize_as report by explicitReport using report_eq

def explicitRun (lo : ∀ i, -(M : Int) ≤ w i) (hi : ∀ i, w i ≤ (M : Int)) :=
  continueWith (fun _ => obtainPrice S ok d lo hi (allowed b small sparse))
    (report S ok d b small sparse w)

theorem run_eq (lo : ∀ i, -(M : Int) ≤ w i) (hi : ∀ i, w i ≤ (M : Int)) :
    explicitRun S ok d b small sparse lo hi = run S ok d b small sparse lo hi := rfl

realize_program_with explicitRun by
  intros
  simp [continueWith,Meter.next]
realize_as run by explicitRun using run_eq

end Diameter.Average
