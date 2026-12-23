module

public import Diameter.Machine.HubInput
public import Diameter.Signed.Uniform

@[expose] public section

/-!
# One program and one time constant for all core columns and hubs
-/

namespace Diameter.Instance
open Machine Analysis

variable {n h f : Nat} (g : Instance n h f) {os : List (Fin n)} {w : Fin h → Int} (l : g.Starred os w)

def hubProgram : Code := .enter (.enter parseHub.machineCode solveHub.machineCode) pack

def HubReports (p : Code) (r : Nat) :=
  ∀ {n h f : Nat} (g : Instance n h f) {os : List (Fin n)} {w : Fin h → Int} (l : g.Starred os w),
    let a := g.solveHub l
    Machine.Runs p (g.hubInput os w) (answer a.out.1 a.out.2) ((r+1)*(a.work+1))

theorem hubJoin (p : Code) (r : Nat)
    (pass : ∀ {n h f : Nat} (g : Instance n h f) {os : List (Fin n)} {w : Fin h → Int} (l : g.Starred os w) (s : Word),
      Shape.nat.atGrade (parseHub.machineRate 0) n (s.atPos 0) →
      Shape.nat.atGrade (parseHub.machineRate 0) h (s.atPos 1) →
      Shape.nat.atGrade (parseHub.machineRate 0) f (s.atPos 2) →
      (Instance.machineShape n h f).atGrade (parseHub.machineRate 0) g (s.atPos 3) →
      (Shape.fin n).list.atGrade (parseHub.machineRate 0) os (s.atPos 4) →
      (hubShape h).atGrade (parseHub.machineRate 0) w (s.atPos 5) →
      Paid (Shape.int.prod Shape.int.list).meter (g.solveHub l)
        r p s (g.solveHub l).work emptyBill) :
    HubReports (.enter (.enter parseHub.machineCode p) pack)
      (plus (parseHub.machineRate 0) r+10) := by
  intro n h f g os w l
  have t := (g.parse_hub os w).enter (Shape.int.prod Shape.int.list).meter (g.solveHub l)
    (l:=r) (u:=p) (r:=(g.solveHub l).work) (e:=emptyBill) (fun s a =>
      pass g l s a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1)
  rw [Nat.zero_max] at t
  obtain ⟨v,m,z⟩ := t rfl
  rw [time_empty] at m
  refine .more (.enter m (packed z)) ?_
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
  omega

theorem hubExec :
    HubReports hubProgram
      (plus (parseHub.machineRate 0) (solveHub.machineRate (parseHub.machineRate 0))+10) :=
  hubJoin solveHub.machineCode (solveHub.machineRate (parseHub.machineRate 0))
    (fun {_ _ _} g {_ _} l => solveHub.machinePaid g l (parseHub.machineRate 0))

theorem hub_uniform {p : Code} {r : Nat} (ev : HubReports p r)
    (N : Nat) (cut : ∀ {i}, N ≤ i → enough i) :
    ∃ C : Nat, 0 < C ∧
      ∀ {n h f : Nat} (g : Instance n h f) (os : List (Fin n)) (w : Fin h → Int), g.Starred os w →
        ∃ (d : Int) (xs : List Int) (t : Nat),
          Machine.Runs p (g.hubInput os w) (.pair (.int d) (.seq (xs.map Word.int))) t ∧
          IsReport g.arcs d xs ∧ Within n g.ceiling C t := by
  refine ⟨constant r (directedBound N),positive_constant ..,?_⟩
  intro n h f g os w l
  refine ⟨_,_,_,ev g l,g.correctH l,bounds r (g.positiveD l.support) ?_ ?_⟩
  · intro big
    exact (g.largeH l big).lift (capacious big).two (by
      unfold Divide.expansionBudget timeBudget
      scale_cases (base n) g.ceiling <;> decide)
  intro big
  have small : n ≤ N := Nat.le_of_lt (Nat.lt_of_not_ge (fun p => big (cut p)))
  exact Nat.le_trans (g.smallH l big) (g.boundedD l.support small)

end Diameter.Instance
