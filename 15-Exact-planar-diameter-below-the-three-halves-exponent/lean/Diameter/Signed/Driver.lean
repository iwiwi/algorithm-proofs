module

public import Diameter.Signed.Promise

@[expose] public section

/-!
# One signed program including the infinite and singleton cases
-/

namespace Diameter.Instance

open Planar.QCircuit Analysis Signed

variable {n h f : Nat} (g : Instance n h f) (l : g.Directed)

def finitePart (p : 0 < h) :=
  if b : enough n then g.finiteLarge l p b
  else smallCase (g.sphereD l.support p) ⟨0,p⟩ g.cost (2*(n*(n*n)))

def components := check g.map (Index.fin n) (Index.fin h) g.cost (absent n)

def solveDirected : Meter (Int × List Int) :=
  if p : 0 < h then
    let a := g.components
    let b := a.work+startup n h f+8
    if a.out = 1 then (g.finitePart l p).add b else ⟨(-1,[]),b⟩
  else ⟨(0,[0]),5⟩

def totalBound (n h f : Nat) := checkFee n h+startup n h f+8+smallFee n h+5

theorem test_spec (l : g.Support) :
    (g.components.out = 1 → Reaches g.arcs) ∧
    (g.components.out ≠ 1 → IsDiameter g.arcs none) :=
  check_spec g.map (Index.fin n) (Index.fin h) g.cost (absent n) ⟨0,g.positiveD l⟩

include l

theorem correctD :
    let q := g.solveDirected l
    IsReport g.arcs q.out.1 q.out.2 := by
  rw [solveDirected]
  split
  next p =>
    dsimp only
    split
    next a =>
      have t := (g.test_spec l.support).1 a
      simp only [Meter.add_out,finitePart]
      split
      next b => exact (g.finiteLarge_spec l p b t).1
      exact (small_spec (g.sphereD l.support p) ⟨0,p⟩ (g.reduce l.support t)).1
    next a => exact .inl ⟨rfl,rfl,(g.test_spec l.support).2 a⟩
  exact g.oneD l.support (by omega)

omit l in
theorem preprocess (l : g.Support) (p : 0 < h) (b : enough n) :
    Power (base n) (g.components.work+startup n h f+8) (E+200) := by
  have e := allowed b l.small (g.sizeD l p)
  power_setup e.space.toBase
  have := e.upper
  have := e.space.toBase.terms e.upper (by decide)
  have := e.darts
  have := e.darts.down (numbers (g.sphereD l p)).2
  have c : g.components.work ≤ checkFee n h := check_cost ..
  apply Power.down _ (Nat.add_le_add_right (Nat.add_le_add_right c (startup n h f)) 8)
  unfold checkFee Strong.fee Strong.adjCost Scatter.fee Strong.twoFee Strong.per Strong.unitFee
    startup
  closed_cost

theorem largeD (b : enough n) : Power (base n) (g.solveDirected l).work (Divide.expansionBudget n g.ceiling+400) := by
  rw [solveDirected]
  have a := (capacious b).toBase
  split
  next p =>
    have c := g.preprocess l.support p b
    dsimp only
    split
    next h =>
      rw [Meter.add_work,finitePart,dite_eq_left b]
      have d := (g.finiteLarge_spec l p b ((g.test_spec l.support).1 h)).2
      exact (c.add d a.two).lift a.two (
        by unfold Divide.expansionBudget; scale_cases (base n) g.ceiling <;> decide)
    exact c.lift a.two (
        by unfold Divide.expansionBudget; scale_cases (base n) g.ceiling <;> decide)
  exact (Power.cap (Nat.le_trans (by decide : 5 ≤ 1152921504606846976) a.big)).lift
    a.two (
        by unfold Divide.expansionBudget; scale_cases (base n) g.ceiling <;> decide)

theorem smallD (b : ¬ enough n) : (g.solveDirected l).work ≤ totalBound n h f := by
  have c : g.components.work ≤ checkFee n h := check_cost ..
  rw [solveDirected]
  unfold totalBound
  split
  next p =>
    dsimp only
    split
    next t =>
      rw [Meter.add_work,finitePart,dite_eq_right b]
      exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right c _) _)
        (small_spec (g.sphereD l.support p) ⟨0,p⟩ (g.reduce l.support ((g.test_spec l.support).1 t))).2)
        (Nat.le_add_right ..)
    dsimp only;omega
  dsimp only;omega

end Diameter.Instance
