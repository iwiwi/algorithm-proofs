module

public import Diameter.PreparePowers

@[expose] public section

/-!
# Paying for compact graphs

In a patch whose size is bounded by the square of a parameter, the
marks are bounded by that parameter. The logarithmic overhead for
holes is kept separate.
-/

namespace Diameter.Analysis

open Planar.QCircuit Opening Opening.Panel Names

variable {B k n h f m j : Nat} {a : Sizes}
  {X Y F : Type} {G : Layout X Y} {face : Y → F}
  {u : Patch G} {o : Origin G} {s : Gallery u face n} {p : u.p.F}

structure PatchSize (B j : Nat) (u : Patch G) : Prop where
  region : Power B u.p.h (2*j)
  marks : Power B u.p.marks j
  holes : Power B u.p.holes 100
  lo : Q ≤ j
  hi : j ≤ half

variable (base : Base B k) (S : G.Sphere face n h f) (size : MapSize B n h f)
  (z : PatchSize B j u)

include base z

theorem capacity : Power B (Live.cap u) (2*j+110) := by
  power_setup base
  have := z.region
  have := z.holes
  have := z.marks
  unfold Live.cap
  variable_cost

theorem toward : Power B (Seeded.cost u.p.h (Live.cap u) k) (2*j+150) := by
  power_setup base
  have := z.region
  have := capacity base z
  unfold Seeded.cost Seeded.fee
  variable_cost

theorem explicit (q : Compact u face n o k) (l : Panel q.r o p k)
    (sites : Power B l.sites.b j) (num : Power B m j) :
    Power B (q.directPrice l m) (3*j+300) := by
  power_setup base
  have := toward base z
  have n := z.region.down q.order
  have hi := z.hi
  have lo := z.lo
  have := logarithms base n (by omega)
  have : Power B (plainCost 1 14) 2 := by
    apply Power.lift (a:=1) _ base.two (by decide)
    exact Power.small (by decide) base.lit
  unfold Compact.directPrice totalFee Names.fee perRep Runs.bill Sort.budget
  variable_cost

include S size in
theorem creation : Power B (Compact.fee u n h f k (n+h+f+1)) (E+3000) := by
  power_setup base
  have := size.high
  have := size.vertices
  have := size.darts
  have := size.faces
  have := size.arcs S u
  have := (size.arcs S u).down u.p.vertices
  have := (size.arcs S u).down u.p.faces
  have := z.marks.lift base.two z.hi
  have := z.holes
  unfold Compact.fee Gallery.fee outerCost locateCost Injection.fee OrbitArray.roundsCost
    Islands.colorCost Components.charge Seeded.fee Enumeration.fee Live.charge Packet.charge
    Cofacial.price Multiple.queryFee
  closed_cost

end Diameter.Analysis
