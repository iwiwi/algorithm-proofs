module

public import Diameter.Machine.Bands
public import Diameter.Signed.Uniform

@[expose] public section

/-!
# One program and one time constant for all lists of scales
-/

namespace Diameter.Instance
open Machine Analysis

variable {n h f : Nat} (g : Instance n h f) {ss : Scales} (l : g.Banded ss)

def bandProgram : Code := .enter (.enter parseBands.machineCode solveBands.machineCode) pack

def BandReports (p : Code) (r : Nat) :=
  ∀ {n h f : Nat} (g : Instance n h f) {ss : Scales} (l : g.Banded ss),
    let a := g.solveBands l
    Machine.Runs p (g.bandInput ss) (answer a.out.1 a.out.2) ((r+1)*(a.work+1))

theorem bandJoin (p : Code) (r : Nat)
    (pass : ∀ {n h f : Nat} (g : Instance n h f) {ss : Scales} (l : g.Banded ss) (s : Word),
      Shape.nat.atGrade (parseBands.machineRate 0) n (s.atPos 0) →
      Shape.nat.atGrade (parseBands.machineRate 0) h (s.atPos 1) →
      Shape.nat.atGrade (parseBands.machineRate 0) f (s.atPos 2) →
      (Instance.machineShape n h f).atGrade (parseBands.machineRate 0) g (s.atPos 3) →
      scaleShape.atGrade (parseBands.machineRate 0) ss (s.atPos 4) →
      Paid (Shape.int.prod Shape.int.list).meter (g.solveBands l)
        r p s (g.solveBands l).work emptyBill) :
    BandReports (.enter (.enter parseBands.machineCode p) pack)
      (plus (parseBands.machineRate 0) r+10) := by
  intro n h f g ss l
  have t := (g.parse_bands ss).enter (Shape.int.prod Shape.int.list).meter (g.solveBands l)
    (l:=r) (u:=p) (r:=(g.solveBands l).work) (e:=emptyBill) (fun s a =>
      pass g l s a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1)
  rw [Nat.zero_max] at t
  obtain ⟨v,m,z⟩ := t rfl
  rw [time_empty] at m
  refine .more (.enter m (packed z)) ?_
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
  omega

theorem bandExec :
    BandReports bandProgram
      (plus (parseBands.machineRate 0) (solveBands.machineRate (parseBands.machineRate 0))+10) :=
  bandJoin solveBands.machineCode (solveBands.machineRate (parseBands.machineRate 0))
    (fun {_ _ _} g {_} l => solveBands.machinePaid g l (parseBands.machineRate 0))

def bandsBound (N : Nat) :=
  peakUpTo (fun i => peakUpTo (bandFee i) (6*N)) N + directedBound N

theorem band_uniform {p : Code} {r : Nat} (ev : BandReports p r)
    (N : Nat) (cut : ∀ {i}, N ≤ i → enough i) :
    ∃ C : Nat, 0 < C ∧
      ∀ {n h f : Nat} (g : Instance n h f) (ss : Scales), g.Banded ss →
        ∃ (d : Int) (xs : List Int) (t : Nat),
          Machine.Runs p (g.bandInput ss) (.pair (.int d) (.seq (xs.map Word.int))) t ∧
          IsReport g.arcs d xs ∧ Within n g.ceiling C t := by
  refine ⟨constant r (bandsBound N),positive_constant ..,?_⟩
  intro n h f g ss l
  refine ⟨_,_,_,ev g l,g.correctB l,bounds r (g.positiveB l) ?_ ?_⟩
  · intro big
    exact g.largeB l big
  intro big
  have small : n ≤ N := Nat.le_of_lt (Nat.lt_of_not_ge (fun p => big (cut p)))
  have j := Nat.le_trans (g.sizeB l) (Nat.mul_le_mul_left 6 small)
  have t : (g.solveBands l).work ≤ bandsBound N :=
    Nat.le_trans (g.costB l (fun c =>
      Nat.le_trans ((g.rebuild ss).out.smallD (g.rebuilt l c) big)
        ((g.rebuild ss).out.boundedD (g.rebuilt l c).support small)))
      (Nat.add_le_add_right (Nat.le_trans (covers (bandFee n) j)
        (covers (fun i => peakUpTo (bandFee i) (6*N)) small)) _)
  exact t

end Diameter.Instance
