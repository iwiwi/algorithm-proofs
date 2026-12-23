module

public import Diameter.Machine.PhaseInput
public import Diameter.Signed.Uniform

@[expose] public section

/-!
# One program and one time constant for all periods and anchors
-/

namespace Diameter.Instance
open Machine Analysis

variable {n h f : Nat} (g : Instance n h f) {o : Fin n} {P B : Nat} (l : g.Phased o P B)

def phaseProgram : Code := .enter (.enter parsePhase.machineCode solvePhase.machineCode) pack

def PhaseReports (p : Code) (r : Nat) :=
  ∀ {n h f : Nat} (g : Instance n h f) {o : Fin n} {P B : Nat} (l : g.Phased o P B),
    let a := g.solvePhase l
    Machine.Runs p (g.phaseInput o P B) (answer a.out.1 a.out.2) ((r+1)*(a.work+1))

theorem phaseJoin (p : Code) (r : Nat)
    (pass : ∀ {n h f : Nat} (g : Instance n h f) {o : Fin n} {P B : Nat} (l : g.Phased o P B) (s : Word),
      Shape.nat.atGrade (parsePhase.machineRate 0) n (s.atPos 0) →
      Shape.nat.atGrade (parsePhase.machineRate 0) h (s.atPos 1) →
      Shape.nat.atGrade (parsePhase.machineRate 0) f (s.atPos 2) →
      (Instance.machineShape n h f).atGrade (parsePhase.machineRate 0) g (s.atPos 3) →
      (Shape.fin n).atGrade (parsePhase.machineRate 0) o (s.atPos 4) →
      Shape.nat.atGrade (parsePhase.machineRate 0) P (s.atPos 5) →
      Shape.nat.atGrade (parsePhase.machineRate 0) B (s.atPos 6) →
      Paid (Shape.int.prod Shape.int.list).meter (g.solvePhase l)
        r p s (g.solvePhase l).work emptyBill) :
    PhaseReports (.enter (.enter parsePhase.machineCode p) pack)
      (plus (parsePhase.machineRate 0) r+10) := by
  intro n h f g o P B l
  have t := (g.parse_phase o P B).enter (Shape.int.prod Shape.int.list).meter (g.solvePhase l)
    (l:=r) (u:=p) (r:=(g.solvePhase l).work) (e:=emptyBill) (fun s a =>
      pass g l s a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2.1)
  rw [Nat.zero_max] at t
  obtain ⟨v,m,z⟩ := t rfl
  rw [time_empty] at m
  refine .more (.enter m (packed z)) ?_
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
  omega

theorem phaseExec :
    PhaseReports phaseProgram
      (plus (parsePhase.machineRate 0) (solvePhase.machineRate (parsePhase.machineRate 0))+10) :=
  phaseJoin solvePhase.machineCode (solvePhase.machineRate (parsePhase.machineRate 0))
    (fun {_ _ _} g {_ _ _} l => solvePhase.machinePaid g l (parsePhase.machineRate 0))

theorem phase_uniform {p : Code} {r : Nat} (ev : PhaseReports p r)
    (N : Nat) (cut : ∀ {i}, N ≤ i → enough i) :
    ∃ C : Nat, 0 < C ∧
      ∀ {n h f : Nat} (g : Instance n h f) (o : Fin n) (P B : Nat), g.Phased o P B →
        ∃ (d : Int) (xs : List Int) (t : Nat),
          Machine.Runs p (g.phaseInput o P B) (.pair (.int d) (.seq (xs.map Word.int))) t ∧
          IsReport g.arcs d xs ∧ Within n g.ceiling C t := by
  refine ⟨constant r (directedBound N),positive_constant ..,?_⟩
  intro n h f g o P B l
  refine ⟨_,_,_,ev g l,g.correctP l,bounds r (g.positiveD l.support) ?_ ?_⟩
  · intro big
    exact (g.largeP l big).lift (capacious big).two (by
      unfold Divide.expansionBudget timeBudget
      scale_cases (base n) g.ceiling <;> decide)
  intro big
  have small : n ≤ N := Nat.le_of_lt (Nat.lt_of_not_ge (fun p => big (cut p)))
  exact Nat.le_trans (g.smallP l big) (g.boundedD l.support small)

end Diameter.Instance
