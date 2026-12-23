module

public import Diameter.Machine.Directed
public import Diameter.Machine.Run

@[expose] public section

/-!
# Packing the directed response in the stated format
-/

namespace Diameter.Instance

open Machine Analysis

variable {n h f : Nat} (g : Instance n h f) (l : g.Directed)

def signedProgram : Code := .enter (.enter parse.machineCode solveDirected.machineCode) pack

def Reports (p : Code) (r : Nat) :=
  ∀ {n h f : Nat} (g : Instance n h f) (l : g.Directed),
    let a := g.solveDirected l
    Machine.Runs p g.input (answer a.out.1 a.out.2) ((r+1)*(a.work+1))

theorem directJoin (p : Code) (r : Nat)
    (pass : ∀ {n h f : Nat} (g : Instance n h f) (l : g.Directed) (s : Word),
      Shape.nat.atGrade (parse.machineRate 0) n (s.atPos 0) →
      Shape.nat.atGrade (parse.machineRate 0) h (s.atPos 1) →
      Shape.nat.atGrade (parse.machineRate 0) f (s.atPos 2) →
      (Instance.machineShape n h f).atGrade (parse.machineRate 0) g (s.atPos 3) →
      Paid (Shape.int.prod Shape.int.list).meter (g.solveDirected l)
        r p s (g.solveDirected l).work emptyBill) :
    Reports (.enter (.enter parse.machineCode p) pack) (plus (parse.machineRate 0) r+10) := by
  intro n h f g l
  have t := g.parse_input.enter (Shape.int.prod Shape.int.list).meter (g.solveDirected l)
    (l:=r) (u:=p) (r:=(g.solveDirected l).work) (e:=emptyBill) (fun s a =>
      pass g l s a.1 a.2.1 a.2.2.1 a.2.2.2.1)
  rw [Nat.zero_max] at t
  obtain ⟨v,m,z⟩ := t rfl
  rw [time_empty] at m
  refine .more (.enter m (packed z)) ?_
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
  omega

theorem directedExec :
    Reports signedProgram (plus (parse.machineRate 0) (solveDirected.machineRate (parse.machineRate 0))+10) :=
  directJoin solveDirected.machineCode (solveDirected.machineRate (parse.machineRate 0))
    (fun g l => solveDirected.machinePaid g l (parse.machineRate 0))

end Diameter.Instance
