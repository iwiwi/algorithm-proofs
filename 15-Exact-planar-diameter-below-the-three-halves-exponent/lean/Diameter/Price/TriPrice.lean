module

public import Diameter.Price.PriceLevel

@[expose] public section

/-!
# Uniform feasible prices on a triangulation
-/

namespace Diameter.Price

open Planar.QCircuit Planar.Credit Meter

open Multiple Seeded

variable {X Y : Type} {G : Layout X Y} {n k : Nat} {I : Index X n}
  {u v : Patch G} {w : Y → Int} {x y : X} {c : Int}

open Analysis

variable {B h t l N m r i j : Nat}

variable {F : Type} {face : Y → F} {f : Nat}

theorem graph_full (u : Patch G) (all : ∀ d, u.kept d) (w : Y → Int) :
    graph u w = network G w := by
  funext x y c
  exact propext ⟨fun ⟨d,_,b⟩ => ⟨d,b⟩,fun ⟨d,b⟩ => ⟨d,all d,b⟩⟩

variable (S : G.Sphere face n h f) (tri : G.Tri) (ok : G.Loopless)
  (d : Y) (b : Space B k) (size : MapSize B n h f)

theorem room (b : Space B k) (size : MapSize B n h f) :
    n ≤ 2^k ∧ h ≤ 2^k :=
  ⟨Nat.le_of_lt (b.fits size.vertices (by decide)),Nat.le_of_lt (b.fits size.darts (by decide))⟩

def triangulation (w : Y → Int) : Meter Table :=
  let p : Start.Legal G := ⟨⟨_,_,_,_,_,⟨S⟩⟩,ok,tri⟩
  let u := Start.start G S.vertices S.darts d p (room b size).2
  u.next (stage32 S.vertices k B w)

theorem root_size {u : Patch G} (b : Space B k) (size : MapSize B n h f)
    (e : u.p.h = h) (a : u.p.marks = 0) (g : u.p.holes = 0) : Size B 32 u := by
  have base := b.toBase
  power_setup base
  refine ⟨e.symm ▸ size.darts,?_,?_,Nat.le_refl _⟩
  · rw [a]
    closed_cost
  rw [g]; exact Nat.zero_le _

theorem total_price {x y : Nat} (b : Space B k) (size : MapSize B n h f)
    (a : x ≤ Assemble.cost h k) (q : Power B y (request 32)) :
    Power B (x+1+y) (request 32+10) := by
  have base := b.toBase
  power_setup base
  have c : Power B (Assemble.cost h k) (E+4000) :=
    (hierarchy_price (W:=0) base size).1.down (Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..))
  have := c.down a
  closed_cost

theorem root_join (safe : Safe (network G w)) {r : Patch G → Meter Table}
    (solves : Works S.vertices w B 32 r) :
    let p : Start.Legal G := ⟨⟨_,_,_,_,_,⟨S⟩⟩,ok,tri⟩
    let a := Start.start G S.vertices S.darts d p (room b size).2
    let z := a.next r
    Feasible (network G w) (price S.vertices z.out) ∧
      Power B z.work (request 32+10) := by
  let p : Start.Legal G := ⟨⟨_,_,_,_,_,⟨S⟩⟩,ok,tri⟩
  let a := Start.start G S.vertices S.darts d p (room b size).2
  have t : graph a.out w = network G w :=
    graph_full _ (Start.full (p:=p) (d:=d) (I:=S.vertices) (J:=S.darts) (cap:=(room b size).2)).2 w
  have empty := Start.empty (p:=p) (d:=d) (I:=S.vertices) (J:=S.darts) (cap:=(room b size).2)
  have r : Size B 32 a.out := root_size b size rfl empty.1 empty.2
  rw [←t] at safe
  have g := solves a.out safe r
  have m := g.correct
  rw [t] at m
  exact ⟨m,total_price b size (x:=a.work) Start.initial_cost g.fast⟩

theorem triangulation_spec (safe : Safe (network G w)) :
    let z := triangulation S tri ok d b size w
    Feasible (network G w) (price S.vertices z.out) ∧
      Power B z.work (request 32+10) :=
  root_join S tri ok d b size safe (at32 b (room b size).1 S.vertices w)

end Diameter.Price
