module

public import Diameter.Hub.Problem
public import Diameter.Many.Full
public import Diameter.Signed.Driver

@[expose] public section

/-!
# Computing the actual diameter, with a cost column for the core
-/

namespace Diameter.Instance

open Planar.QCircuit Analysis Signed

variable {n h f : Nat} (g : Instance n h f) {os : List (Fin n)} {w : Fin h → Int} (l : g.Starred os w)

theorem Starred.support {g : Instance n h f} (l : g.Starred os w) : g.Support :=
  ⟨l.base.simple,l.base.embedding,l.base.sphere,l.base.euler,l.bounds,l.base.small,l.safe⟩

include l

theorem contact : Many.Spokes g.arcs (g.core w).arcs os where
  project := by
    rintro x y c ⟨d,f,rfl,rfl,rfl⟩
    have le : g.cost d ≤ w d := (l.incident d).elim Int.le_of_eq And.left
    have u : (g.core w).cost d ≤ (absent n : Int) :=
      ((g.core w).priceBounds l.base.support d).2
    change w d ≠ _ at f
    change w d ≤ _ at u
    exact ⟨g.cost d,.one ⟨d,by omega,rfl,rfl,rfl⟩,le⟩
  contact := by
    rintro x y c ⟨d,f,rfl,rfl,rfl⟩
    rcases l.incident d with e|e
    · exact .inl ⟨d,by change w d ≠ _;rwa [←e],rfl,rfl,e.symm⟩
    exact .inr e.2

theorem roomH : Many.smallSet n os.length := by
  unfold Many.smallSet Many.height Phase.size depth
  rw [Nat.add_assoc,show 1+2=3 from rfl]
  exact l.count

def hubLarge (p : 0 < h) (b : enough n) :=
  Many.run (g.sphereD l.support p) l.base.simple.1 ⟨0,p⟩ b l.base.small (g.sizeD l.support p)
    os (w:=g.cost) (c:=w)
    (fun d => (g.priceBounds l.support d).1) (fun d => (g.priceBounds l.support d).2)
    (fun d => ((g.core w).priceBounds l.base.support d).1)
    (fun d => ((g.core w).priceBounds l.base.support d).2)

theorem hubLarge_spec (p : 0 < h) (b : enough n) (full : Reaches g.arcs) :
    let z := g.hubLarge l p b
    IsReport g.arcs z.out.1 z.out.2 ∧ Power (base n) z.work (Divide.expansionBudget n g.ceiling+26100) :=
  Many.run_spec (g.sphereD l.support p) l.base.simple.1 ⟨0,p⟩ b l.base.small (g.sizeD l.support p)
    os (w:=g.cost) (c:=w)
    (fun d => (g.priceBounds l.support d).1) (fun d => (g.priceBounds l.support d).2)
    (fun d => ((g.core w).priceBounds l.base.support d).1)
    (fun d => ((g.core w).priceBounds l.base.support d).2)
    (g.contact l) (g.reduce l.support full) ((g.core w).reduce l.base.support (l.connected full))
    ((g.core w).mean l.base p (l.connected full)) (g.roomH l)

def hubPart (p : 0 < h) :=
  if b : enough n then g.hubLarge l p b
  else smallCase (g.sphereD l.support p) ⟨0,p⟩ g.cost (2*(n*(n*n)))

def solveHub : Meter (Int × List Int) :=
  if p : 0 < h then
    let a := g.components
    let b := a.work+startup n h f+8
    if a.out = 1 then (g.hubPart l p).add b else ⟨(-1,[]),b⟩
  else ⟨(0,[0]),5⟩

theorem correctH :
    let q := g.solveHub l
    IsReport g.arcs q.out.1 q.out.2 := by
  rw [solveHub]
  split
  next p =>
    dsimp only
    split
    next a =>
      have t := (g.test_spec l.support).1 a
      simp only [Meter.add_out,hubPart]
      split
      next b => exact (g.hubLarge_spec l p b t).1
      exact (small_spec (g.sphereD l.support p) ⟨0,p⟩ (g.reduce l.support t)).1
    next a => exact .inl ⟨rfl,rfl,(g.test_spec l.support).2 a⟩
  exact g.oneD l.support (by omega)

theorem largeH (b : enough n) : Power (base n) (g.solveHub l).work (Divide.expansionBudget n g.ceiling+26200) := by
  rw [solveHub]
  have a := (capacious b).toBase
  split
  next p =>
    have c := g.preprocess l.support p b
    dsimp only
    split
    next h =>
      rw [Meter.add_work,hubPart,dite_eq_left b]
      have d := (g.hubLarge_spec l p b ((g.test_spec l.support).1 h)).2
      exact (c.add d a.two).lift a.two (
        by unfold Divide.expansionBudget; scale_cases (base n) g.ceiling <;> decide)
    exact c.lift a.two (
        by unfold Divide.expansionBudget; scale_cases (base n) g.ceiling <;> decide)
  exact (Power.cap (Nat.le_trans (by decide : 5 ≤ 1152921504606846976) a.big)).lift
    a.two (
        by unfold Divide.expansionBudget; scale_cases (base n) g.ceiling <;> decide)

theorem smallH (b : ¬ enough n) : (g.solveHub l).work ≤ totalBound n h f := by
  have c : g.components.work ≤ checkFee n h := check_cost ..
  rw [solveHub]
  unfold totalBound
  split
  next p =>
    dsimp only
    split
    next t =>
      rw [Meter.add_work,hubPart,dite_eq_right b]
      exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right c _) _)
        (small_spec (g.sphereD l.support p) ⟨0,p⟩ (g.reduce l.support ((g.test_spec l.support).1 t))).2)
        (Nat.le_add_right ..)
    dsimp only;omega
  dsimp only;omega

end Diameter.Instance
