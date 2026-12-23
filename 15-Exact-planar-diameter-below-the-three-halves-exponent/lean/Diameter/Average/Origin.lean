module

public import Diameter.Average.Compute

@[expose] public section

/-!
# An exact potential from one search toward a root
-/

namespace Diameter.Average

open Planar.QCircuit Planar.Credit Meter

open Analysis Multiple Signed Price

variable {X Y F : Type} {A : Layout X Y} {face : Y → F} {n h f W k M s : Nat}
    {w : Y → Int} {H : Graph X} {δ : X → X → Int} {p : X → Int} {o : X}
    {q : Y → Nat}

open Seeded

def origin (A : Layout X Y) (I : Index X n) (J : Index Y h) (o : X)
    (w : Y → Int) (p : X → Int) (k : Nat) : Meter (X → Int) :=
  let es := Direct.arcs A J (changeCost A w p)
  let a := Seeded.toward I es o k
  ⟨fun x => Seeded.read I a.out x + p x - p o,5*h+8+a.work⟩

theorem origin_spec (I : Index X n) (J : Index Y h) (o : X) (p : X → Int)
    (f : Feasible (network A w) p)
    (real : Simulates H (network A w) id)
    (sub : ∀ x y c, H x y c → network A w x y c) (full : Reaches H)
    (cap : n+h < 2^k) :
    let z := origin A I J o w p k
    (∀ x, Shortest H x o (z.out x)) ∧ z.work ≤ 5*h+8+Seeded.cost n h k := by
  let es := Direct.arcs A J (changeCost A w p)
  have len : es.length = h := (List.length_map _).trans J.length
  have eq : net es = shift (network A w) p := changed_net ..
  have r : Reaches (network A w) := by
    intro x y
    obtain ⟨_,q⟩ := full x y
    exact ⟨_,q.lift sub⟩
  have sim : Simulates (network A w) H id :=
    fun x y c e => ⟨_,.one (sub x y c e),Int.le_refl _⟩
  have a := f.nonnegative
  have b := Reaches.shifted r p
  rw [←eq] at a b
  obtain ⟨front,t⟩ := toward_spec I o a (fun x => b x o) (k:=k) (by rw [len];exact cap)
  rw [eq] at front
  rw [len] at t
  exact ⟨fun x => equiv_dist real sim (unprice (front x)),Nat.add_le_add_left t _⟩

end Diameter.Average
