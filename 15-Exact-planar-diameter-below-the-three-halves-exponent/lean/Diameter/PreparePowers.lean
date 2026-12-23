module

public import Diameter.PanelPowers

@[expose] public section

/-!
# Full preprocessing costs for one hole
-/

namespace Diameter.Analysis

open Planar.QCircuit Opening Opening.Panel Cuts.Frame

variable {B k n h f m j N A v : Nat} {a : Sizes}
  {X Y F : Type} {G : Layout X Y} {face : Y → F}
  {u : Patch G} {o : Origin G} {s : Gallery u face n} {p : u.p.F}
  (base : Base B k) (S : G.Sphere face n h f) (size : MapSize B n h f)
  (l : Panel s o p k) (amp : Magnitudes B a)

include base S size amp

theorem Wide.prepare (w : Wide B a)
    (sites : Power B l.sites.b (half-4*Q+loss B a.W+5000))
    (num : Power B m (half-159*Q+loss B a.W+5002)) (micro : Power B j (half-11*Q+3*loss B a.W+5002))
    (rows : Power B N (E+5000)) (classes : Power B A (1680*Q+6000)) :
    Power B (l.prepareCost m j N A a) (E+half-11*Q+3*loss B a.W+30000) := by
  power_setup base
  have ns := sites.lift (d:=half) base.two (by scale_cases B a.W <;> decide)
  have nm := num.lift (d:=half) base.two (by scale_cases B a.W <;> decide)
  have nj := micro.lift (d:=half) base.two (by scale_cases B a.W <;> decide)
  have width : Power B a.T (155*Q) := Nat.le_of_eq w.width
  have width' : Power B a.micro (7*Q) := w.micro_bound base
  have := localStrings base S size l amp ns
  have := fanPanels base S size l nm (w.names base) (.inr rfl)
  have := naming base ns rows (by decide) num width (w.names base) (by decide)
  have := naming base ns rows (by decide) micro width' (w.micro_names base) (by decide)
  have := dictionary base rows micro (w.micro_names base) width' (by decide)
  have := divide base width' (w.names base) (w.micro_names base) nj
  have := w.solve base sites num micro rows classes
  unfold prepareCost arrangeCost nameCost farCost
  rw [materialCost,ite_eq_right (w.notOne base)]
  change Power B _ _
  simp only [Sizes.R,Sizes.L] at *
  scale_cases B a.W <;> closed_cost

theorem Narrow.prepare (w : Narrow a) (lo : Q ≤ v) (hi : v ≤ half)
    (sites : Power B l.sites.b v)
    (num : Power B m v) (micro : Power B j v)
    (rows : Power B N (2*v+2*Q)) (threshold : Power B a.D (2*v+2*Q+1)) :
    Power B (l.prepareCost m j N 1 a) (max (E+Q+6200) (3*v+2*Q+500)+100) := by
  power_setup base
  have ns := sites.lift base.two hi
  have nm := num.lift base.two hi
  have one : Power B 1 1 := Power.cap (Nat.le_trans (by decide) base.two)
  have log : 2*v+2*Q ≤ 1152921504606846976 := by omega
  have := spelled base lo hi rows sites (panelSizes base S size l).1 amp.pad
  have := fanPanels base S size l nm one (.inl rfl)
  have := naming base ns rows log num one one (by omega)
  have := naming base ns rows log micro one one (by omega)
  have := dictionary base rows micro one one (by omega)
  have := divide_one base micro
  have z := w.solve base lo sites num micro rows threshold
  rw [w.names] at z
  unfold prepareCost arrangeCost nameCost farCost
  rw [materialCost,w.names,w.micro_names,w.width,ite_eq_left rfl,w.micro,show types 1 a.W = 1 by simp [types]]
  variable_cost

end Diameter.Analysis
