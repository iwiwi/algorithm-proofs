module

public import Diameter.Machine.LoopPrograms
public meta import Diameter.Machine.Emit

@[expose] public section

open Diameter Diameter.Machine Planar.QCircuit

set_option maxHeartbeats 2000000

/-!
# Charging list-valued recursions, table trees and first-hit deletion

The counters for routines without a work field measure a whole pass.
The laws below connect the emitted programs to the original lists.
-/

open Diameter.Search

def Diameter.Search.Incidence.flatten.machineCost (_ : Nat) (bs : List Block) :=
  1+bs.length+2*Incidence.arcs bs

realize_rec Search.Incidence.flatten by
  intro j bs U
  cases bs <;> simp [Safe,reserve,Incidence.flatten.machineCost,Incidence.arcs,endpoints] <;> omega

realize_program_with Search.Incidence.make by
  intro n a
  simp [Incidence.flatten.machineCost]
  omega

def Diameter.CycleOrder.path.machineCost {D : Type} (_ : D → D) (n : Nat) (_ : D) := n+1

realize_rec CycleOrder.path by
  intro D f n d U
  cases n <;> simp [Safe,reserve,CycleOrder.path.machineCost]

def Diameter.Analysis.levels.machineCost (_ j : Nat) := j+1

realize_rec Analysis.levels by
  intro B j U
  cases j <;> simp [Safe,reserve,Analysis.levels.machineCost]

def Diameter.Buckets.scan.machineCost (_ : Nat → Nat) (n _ _ : Nat) := n+1

realize_rec Buckets.scan by
  intro v n i s U
  cases n <;> simp [Safe,reserve,Buckets.scan.machineCost]

def Planar.Credit.total.machineCost {A : Type} (_ : A → Nat) (l : List A) := l.length+1

realize_rec Planar.Credit.total by
  intro A f l U
  cases l <;> simp [Safe,reserve,Planar.Credit.total.machineCost]

realize_rec Rope.equal by
  intro l u h a x y U
  cases h
  · simp [Safe]
  simp only
  split
  · simp [Safe]
  split
  · simp [Safe]
  cases x <;> cases y <;> simp [Safe,reserve,Nat.mul_add] <;> omega



namespace Diameter.Machine

def omitFirst {X : Type} (p : X → Bool) : List X → List X
  | [] => []
  | x::xs => if p x then xs else x::omitFirst p xs

def omitFirst.machineCost {X : Type} (_ : X → Bool) (xs : List X) := xs.length+1

realize_rec omitFirst by
  intro X p xs U
  cases xs
  · simp [Safe,omitFirst.machineCost]
  simp only
  split <;> simp [Safe,reserve,omitFirst.machineCost]

theorem omit_eq {X : Type} [BEq X] (x : X) (xs : List X) :
    omitFirst (fun y => y == x) xs = xs.erase x := by
  induction xs <;> simp [omitFirst,List.erase_cons, *]

theorem Paid.omit {X : Type} [BEq X] {A : Shape X} {x : X} {xs : List X}
    {k q : Nat} {p : Code} {s : Word} {d : Bill}
    (a : Paid A.list (omitFirst (fun y => y == x) xs) k p s q d) :
    Paid A.list (xs.erase x) k p s q d := by rwa [omit_eq] at a

end Diameter.Machine
