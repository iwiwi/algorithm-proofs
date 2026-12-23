module

public import Diameter.Hub.Cap

@[expose] public section

/-!
# All sources together, one materialized vector per level
-/

namespace Diameter.Hub

open Planar.QCircuit

variable {X : Type} {n L C : Nat} {Z : X → X → Int}

def fill (I : Index X n) (f : X → Nat) : Meter (Array Nat) :=
  Slots.store I (fun x => ⟨f x,1⟩)

def save (I : Index X n) (f : X → Int) : Meter (Array Int) :=
  Slots.store I (fun x => ⟨f x,1⟩)

def step (I : Index X n) (k : Array Nat) (L i : Nat) (a M : X → Int) :=
  fill I (fun x =>
    let j := Slots.atKey I k x
    choose j (M x) (floorAt L i (right j) (a x)))

def keep (I : Index X n) (k : Array Nat) (L i : Nat) (a M : X → Int) (u : Array Int) :=
  save I (fun x => max (Slots.atKey I u x)
    (min (M x) (floorAt L i (right (Slots.atKey I k x)) (a x))))

def bottom (I : Index X n) (k : Array Nat) (L : Nat) (a M : X → Int) :=
  save I (fun x => min (M x) (floorAt L 0 (Slots.atKey I k x) (a x)))

variable (I : Index X n)

theorem fill_cost (f : X → Nat) : (fill I f).work ≤ 2+5*n :=
  Slots.cost (k:=1) I (fun _ => Nat.le_refl _)

theorem save_cost (f : X → Int) : (save I f).work ≤ 2+5*n :=
  Slots.cost (k:=1) I (fun _ => Nat.le_refl _)

end Diameter.Hub
