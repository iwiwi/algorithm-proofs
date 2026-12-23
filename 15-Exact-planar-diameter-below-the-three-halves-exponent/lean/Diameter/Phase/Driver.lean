module

public import Diameter.Phase.Full
public import Diameter.Signed.Driver

@[expose] public section

/-!
# Directed input with a supplied anchor, spacing and tolerance
-/

namespace Diameter.Instance

open Planar.QCircuit Analysis Signed

variable {n h f : Nat} (g : Instance n h f) {o : Fin n} {P B : Nat} (l : g.Phased o P B)

theorem Phased.support {g : Instance n h f} (l : g.Phased o P B) : g.Support :=
  ⟨l.simple,l.embedding,l.sphere,l.euler,l.bounds,l.small,l.safe⟩

theorem lightP {Z : Fin n → Fin n → Int} (a : g.Mean Z) :
    Phase.light (Index.fin h) (Phase.edge g.map Z) n g.ceiling := by
  obtain ⟨s,p,q,r⟩ := a
  refine ⟨s,p,q,?_⟩
  rw [sumOf,Index.list,List.map_ofFn]
  exact r

include l

theorem promiseP (p : 0 < h) (full : Reaches g.arcs) :
    Phase.promised g.map (g.sphereD l.support p).darts g.arcs n g.ceiling o P B := by
  obtain ⟨δ,K,L,r,t,i,j⟩ := l.trips full
  obtain ⟨a,b⟩ := l.spacing
  refine ⟨δ,K,L,r,⟨Int.natCast_nonneg _,by omega,fun x y => (t x y).1,
    fun x y => (t x y).2.1,fun x y => (t x y).2.2⟩,
    Int.ofNat_le.mpr b,g.lightP i,g.lightP j⟩

def phaseLarge (p : 0 < h) (b : enough n) :=
  Phase.run (g.sphereD l.support p) l.simple.1 ⟨0,p⟩ b l.small (g.sizeD l.support p)
    o P B (w:=g.cost) (fun d => (g.priceBounds l.support d).1) (fun d => (g.priceBounds l.support d).2)

theorem phaseLarge_spec (p : 0 < h) (b : enough n) (full : Reaches g.arcs) :
    let z := g.phaseLarge l p b
    IsReport g.arcs z.out.1 z.out.2 ∧ Power (base n) z.work (Divide.expansionBudget n g.ceiling+300) :=
  Phase.run_spec (g.sphereD l.support p) l.simple.1 ⟨0,p⟩ b l.small (g.sizeD l.support p)
    o P B (g.reduce l.support full) (g.promiseP l p full)
    (fun d => (g.priceBounds l.support d).1) (fun d => (g.priceBounds l.support d).2)

def phasePart (p : 0 < h) :=
  if b : enough n then g.phaseLarge l p b
  else smallCase (g.sphereD l.support p) ⟨0,p⟩ g.cost (2*(n*(n*n)))

def solvePhase : Meter (Int × List Int) :=
  if p : 0 < h then
    let a := g.components
    let b := a.work+startup n h f+8
    if a.out = 1 then (g.phasePart l p).add b else ⟨(-1,[]),b⟩
  else ⟨(0,[0]),5⟩

theorem correctP :
    let q := g.solvePhase l
    IsReport g.arcs q.out.1 q.out.2 := by
  rw [solvePhase]
  split
  next p =>
    dsimp only
    split
    next a =>
      have t := (g.test_spec l.support).1 a
      simp only [Meter.add_out,phasePart]
      split
      next b => exact (g.phaseLarge_spec l p b t).1
      exact (small_spec (g.sphereD l.support p) ⟨0,p⟩ (g.reduce l.support t)).1
    next a => exact .inl ⟨rfl,rfl,(g.test_spec l.support).2 a⟩
  exact g.oneD l.support (by omega)

theorem largeP (b : enough n) : Power (base n) (g.solvePhase l).work (Divide.expansionBudget n g.ceiling+400) := by
  rw [solvePhase]
  have a := (capacious b).toBase
  split
  next p =>
    have c := g.preprocess l.support p b
    dsimp only
    split
    next h =>
      rw [Meter.add_work,phasePart,dite_eq_left b]
      have d := (g.phaseLarge_spec l p b ((g.test_spec l.support).1 h)).2
      exact (c.add d a.two).lift a.two (
        by unfold Divide.expansionBudget; scale_cases (base n) g.ceiling <;> decide)
    exact c.lift a.two (
        by unfold Divide.expansionBudget; scale_cases (base n) g.ceiling <;> decide)
  exact (Power.cap (Nat.le_trans (by decide : 5 ≤ 1152921504606846976) a.big)).lift
    a.two (
        by unfold Divide.expansionBudget; scale_cases (base n) g.ceiling <;> decide)

theorem smallP (b : ¬ enough n) : (g.solvePhase l).work ≤ totalBound n h f := by
  have c : g.components.work ≤ checkFee n h := check_cost ..
  rw [solvePhase]
  unfold totalBound
  split
  next p =>
    dsimp only
    split
    next t =>
      rw [Meter.add_work,phasePart,dite_eq_right b]
      exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right c _) _)
        (small_spec (g.sphereD l.support p) ⟨0,p⟩ (g.reduce l.support ((g.test_spec l.support).1 t))).2)
        (Nat.le_add_right ..)
    dsimp only;omega
  dsimp only;omega

end Diameter.Instance
