module

public import Diameter.NamePowers

@[expose] public section

/-!
# Opening, scoring, and naming costs on one actual panel
-/

namespace Diameter.Analysis

open Planar.QCircuit Opening Opening.Panel

structure MapSize (B n h f : Nat) : Prop where
  high : Power B (n+h+f+1) (E+2000)

structure Magnitudes (B : Nat) (a : Sizes) : Prop where
  weight : Power B a.W weightPower
  pad : Power B a.P (2*E)
  range : Power B a.H (4*E)

variable {B k n h f m b r W x j N A : Nat} {a : Sizes}
  {X Y F : Type} {G : Layout X Y} {face : Y → F}
  {u : Patch G} {o : Origin G} {s : Gallery u face n} {p : u.p.F}
  (base : Base B k) (S : G.Sphere face n h f) (size : MapSize B n h f)
  (l : Panel s o p k)

include size

theorem MapSize.vertices : Power B n (E+2000) := size.high.down (by omega)
theorem MapSize.darts : Power B h (E+2000) := size.high.down (by omega)
theorem MapSize.faces : Power B f (E+2000) := size.high.down (by omega)

include S

theorem MapSize.arcs (u : Patch G) : Power B u.p.h (E+2000) :=
  size.darts.down (dart_bound u S.darts)

include base

theorem panelSizes :
    Power B l.sectionAt.vertices.n (E+2000) ∧ Power B l.sectionAt.darts.n (E+3000) ∧
    Power B l.sectionAt.faces.n (E+2000) ∧ Power B l.rim.m (E+2000) ∧
    Power B l.sites.b (E+2000) := by
  obtain ⟨v,e,w⟩ := Gallery.sizes S s l.sectionAt
  have g := dart_bound u S.darts
  have r := l.rim.bound
  have t := l.sites.bound
  refine ⟨size.high.down (by omega),?_,size.high.down (by omega),size.high.down (by omega),
    size.high.down (by omega)⟩
  exact ((size.darts.add size.darts base.two).lift base.two (by decide)).down e

theorem misc (v : Patch G) :
    Power B (l.targetCost v) (E+4000) ∧ Power B l.gridPrice (E+4000) := by
  power_setup base
  obtain ⟨vertices,_,_,_,sites⟩ := panelSizes base S size l
  have := size.vertices
  have := (size.arcs S v).down v.p.vertices
  constructor
  · unfold targetCost Injection.fee Enumeration.fee
    closed_cost
  unfold gridPrice Cuts.splitFee Cuts.fee Enumeration.fee
  closed_cost

theorem fanPanels (num : Power B m half) (names : Power B r x)
    (fixed : x = 1 ∨ x = 1434*Q) : Power B (l.priceAll m r) (E+7000+x) := by
  power_setup base
  obtain ⟨v,e,h,b,s⟩ := panelSizes base S size l
  have := fan base names (v.lift base.two (by decide)) (e.lift base.two (by decide))
    (h.lift base.two (by decide)) (b.lift base.two (by decide))
    (num.lift base.two (by decide)) fixed
  unfold priceAll putFee Cuts.fee Injection.fee
  rcases fixed with rfl|rfl <;> closed_cost

theorem localStrings (amp : Magnitudes B a) (sites : Power B l.sites.b half) :
    Power B (stringCost l.sectionAt.vertices.n l.sectionAt.darts.n l.rim.m l.sites.b
      k a.P a.W) (E+13*Q+6200) := by
  obtain ⟨v,e,_,b,_⟩ := panelSizes base S size l
  exact strings base (v.lift base.two (by decide)) (e.lift base.two (by decide))
    (b.lift base.two (by decide)) sites amp.weight amp.pad

end Diameter.Analysis
