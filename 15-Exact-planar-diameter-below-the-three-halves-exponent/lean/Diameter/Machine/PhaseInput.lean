module

public import Diameter.Machine.Phase
public meta import Diameter.Machine.Emit

@[expose] public section

open Diameter Diameter.Machine Planar.QCircuit

set_option maxHeartbeats 500000

/-! Entry to the phase solver uses three more integers. -/

namespace Diameter.Phase

open Analysis Multiple Signed Price Average

variable {Y F : Type} {n h f W M : Nat} {A : Layout (Fin n) Y} {face : Y → F}
    {w : Y → Int} (S : A.Sphere face n h f) (ok : A.Loopless) (d : Y)
    (b : enough n) (small : W^wider ≤ n) (sparse : h ≤ 6*n)
    (o : Fin n) (P t : Int)

def explicitReport (w : Y → Int) (a : Array Int) :=
  let v := origin A S.vertices S.darts o w (Slots.atKey S.vertices a) (width n)
  Average.assemble v (fixed S ok d b small sparse P t w v.out)

theorem report_eq (w : Y → Int) (a : Array Int) :
    explicitReport S ok d b small sparse o P t w a = report S ok d b small sparse o P t w a := rfl

realize_program_with explicitReport by
  intros
  simp [Average.assemble,Signed.result,Meter.add]
  omega
realize_as report by explicitReport using report_eq

def explicitRun (lo : ∀ i, -(M : Int) ≤ w i) (hi : ∀ i, w i ≤ (M : Int)) :=
  continueWith (fun _ => obtainPrice S ok d lo hi (allowed b small sparse))
    (report S ok d b small sparse o P t w)

theorem run_eq (lo : ∀ i, -(M : Int) ≤ w i) (hi : ∀ i, w i ≤ (M : Int)) :
    explicitRun S ok d b small sparse o P t lo hi = run S ok d b small sparse o P t lo hi := rfl

realize_program_with explicitRun by
  intros
  simp [continueWith,Meter.next]
realize_as run by explicitRun using run_eq

end Diameter.Phase

namespace Diameter.Instance

realize_program_with phaseLarge by intros; simp
realize_program_with phasePart by
  intros
  split <;> simp
realize_program_with solvePhase by
  intros
  split
  · simp only
    split <;> simp [Meter.add] <;> omega
  simp

variable {n h f : Nat}

def parsePhase (j P B n h f W : Nat) (v : List (Fin n)) (r u : List (Fin h))
    (a : List (Fin f)) (w : List Int) (pv : v.length = h) (pr : r.length = h)
    (pu : u.length = h) (pa : a.length = h) (pw : w.length = h) (pos : j < n) :=
  let t := parse n h f W v r u a w pv pr pu pa pw
  (n,h,f,t.2.2.2.1,(⟨j,pos⟩ : Fin n),P,B,())

realize_program parsePhase

/-- Anchor number, period and radius precede the ordinary input. -/
def phaseInput (g : Instance n h f) (o : Fin n) (P B : Nat) :=
  Word.pair (.number o.val) (.pair (.number P) (.pair (.number B) g.input))

theorem parse_phase (g : Instance n h f) (o : Fin n) (P B : Nat) :
    Paid (Shape.nat.prod (Shape.nat.prod (Shape.nat.prod
      ((Instance.machineShape n h f).prod
        ((Shape.fin n).prod (Shape.nat.prod (Shape.nat.prod Shape.unit)))))))
      (n,h,f,g,o,P,B,()) (parsePhase.machineRate 0) parsePhase.machineCode
      (g.phaseInput o P B) 0 emptyBill := by
  have p := parsePhase.machinePaid o.val P B n h f g.ceiling (List.ofFn g.map.vertex)
    (List.ofFn g.map.rev) (List.ofFn g.map.rot) (List.ofFn g.face) (List.ofFn g.cost)
    List.length_ofFn List.length_ofFn List.length_ofFn List.length_ofFn List.length_ofFn
    o.isLt 0 (g.phaseInput o P B) rfl rfl rfl rfl rfl rfl rfl
    (finColumn _) (finColumn _) (finColumn _) (finColumn _) (intColumn _)
  simp only [parsePhase,parse,load_ofFn] at p
  exact p

end Diameter.Instance
