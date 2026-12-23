module

public import Diameter.Many.Full
public import Diameter.Machine.Hub
public meta import Diameter.Machine.Emit

@[expose] public section

open Diameter Diameter.Machine Planar.QCircuit

set_option maxHeartbeats 650000

/-!
# Charging the full recursive program for multiple restrictions
-/

namespace Diameter.Many

realize_rec load by
  intro X n I f xs U
  pay_cases xs

realize_program_with compress by intros; simp; omega
realize_program joined
realize_program label
realize_program request
realize_program narrow
realize_program height
realize_program zeros

realize_rec drive by
  intro X n I L get g ws t i k U
  cases g
  · simp [Safe]
  cases ws
  · simp [Safe,Meter.add];omega
  cases i <;> simp [Safe,reserve,Nat.mul_add] <;> omega

realize_program_with solve by intros; simp; omega
realize_program reward
realize_program_with call by intros; simp; omega
realize_program_with rows by intros; simp
realize_program_with one by intros; simp; omega
realize_program_with tables by intros; simp

open Analysis Multiple Signed Price Average

variable {Y F : Type} {n h f W M : Nat} {A : Layout (Fin n) Y} {face : Y → F}
    {w c : Y → Int} (S : A.Sphere face n h f) (ok : A.Loopless) (d : Y)
    (z : enough n) (small : W^wider ≤ n) (sparse : h ≤ 6*n)
    (os : List (Fin n))

def compiledReport (c : Y → Int) (p : Fin n → Int) (ws : List Layer) :=
  Hub.collect (fun _ => Average.recover S ok d z sparse W small c p)
    (fun u => rows S ok d z small sparse p (data S.darts u) ws)

theorem report_eq (c : Y → Int) (p : Fin n → Int) (ws : List Layer) :
    compiledReport S ok d z small sparse c p ws = report S ok d z small sparse c p ws := rfl

realize_program compiledReport
realize_as report by compiledReport using report_eq

def afterVectors (c : Y → Int)
    (left : Nat → Meter (List Layer))
    (right : Nat → Meter (Fin n → Int)) : Meter (Int × List Int) :=
  let t := left 0
  let v := right 0
  let r := report S ok d z small sparse c v.out t.out
  ⟨r.out,t.work+v.work+11+r.work⟩

realize_program_with afterVectors by intros; simp; omega

def compiledJoin (w c : Y → Int) (x y : Array Int) :=
  afterVectors S ok d z small sparse c (fun _ => tables S w (Slots.atKey S.vertices x) os)
    (fun _ => Hub.toward S (A.vertex d) c (Slots.atKey S.vertices y))

theorem join_eq (w c : Y → Int) (x y : Array Int) :
    compiledJoin S ok d z small sparse os w c x y =
      join S ok d z small sparse os w c x y := rfl

realize_program compiledJoin
realize_as join by compiledJoin using join_eq

def compiledRun (lo : ∀ i, -(M : Int) ≤ w i) (hi : ∀ i, w i ≤ (M : Int))
    (lc : ∀ i, -(M : Int) ≤ c i) (hc : ∀ i, c i ≤ (M : Int)) :=
  Hub.useBoth (fun _ => obtainPrice S ok d lo hi (allowed z small sparse))
    (fun _ => obtainPrice S ok d lc hc (allowed z small sparse))
    (join S ok d z small sparse os w c)

theorem run_eq (lo : ∀ i, -(M : Int) ≤ w i) (hi : ∀ i, w i ≤ (M : Int))
    (lc : ∀ i, -(M : Int) ≤ c i) (hc : ∀ i, c i ≤ (M : Int)) :
    compiledRun S ok d z small sparse os lo hi lc hc =
      run S ok d z small sparse os lo hi lc hc := rfl

realize_program compiledRun
realize_as run by compiledRun using run_eq

end Diameter.Many
