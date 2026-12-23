module

public import Diameter.OpenRotation

@[expose] public section

/-!
# Inverting an injection by a dense table

Combine a rank dictionary and an array of the preimages. Absent
keys have an explicit marker.
-/

namespace Diameter.Injection

open Planar.QCircuit Cycles

variable {X Y : Type} {n m k : Nat} {e : X → Y}
  {I : Index X n} {J : Index Y m}

def inverse (I : Index X n) (J : Index Y m) (e : X → Y) : Meter (Y → Option X) :=
  let xs := I.list
  let t := Positions.build (code J) 0 (xs.map e)
  let a := xs.toArray
  let tab := Slots.store J (fun y =>
    let j := Positions.find (code J) t.out y
    ⟨j.out.bind (fun i => a[i]?),j.work+2⟩)
  ⟨Slots.atKey J tab.out,t.work+5*n+tab.work+4⟩

def fee (n m k : Nat) := 1+n*(k+3)+5*n+(2+(k+3+4)*m)+4

theorem inverse_spec (one : ∀ x y, e x = e y → x = y) (I : Index X n) (J : Index Y m)
    (cap : m ≤ 2^k) :
    let a := inverse I J e
    (∀ y x, a.out y = some x ↔ e x = y) ∧ a.work ≤ fee n m k := by
  let xs := I.list
  let t := Positions.build (code J) 0 (xs.map e)
  have rank : Positions.Ranks (code J) t.out (xs.map e) :=
    Positions.built (codes J cap) (map_nodup I.unique one)
  constructor
  · intro y x
    rw [inverse]
    dsimp only
    rw [Slots.load]
    change ((Positions.find (code J) t.out y).out.bind (fun i => xs.toArray[i]?)) = some x ↔ _
    simp only [Option.bind_eq_some_iff,List.getElem?_toArray,rank y,List.getElem?_map]
    constructor
    · rintro ⟨i,p,q⟩
      rw [q] at p
      exact Option.some.inj p
    intro eq
    obtain ⟨i,q⟩ := List.mem_iff_getElem?.mp (I.all x)
    exact ⟨i,by change xs[i]?.map e = _; rw [show xs[i]? = some x from q,←eq]; rfl,q⟩
  have cost := Positions.build_cost (codes J cap) 0 (xs.map e)
  rw [List.length_map,show xs.length = n from I.length] at cost
  unfold inverse fee
  dsimp only
  refine Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right cost _) ?_) _
  exact Slots.cost J (fun y => Nat.add_le_add_right (Positions.find_cost (codes J cap) t.out y) 2)

def present (p : Y → Option X) (y : Y) := (p y).isSome

theorem present_iff {p : Y → Option X} (ok : ∀ y x, p y = some x ↔ e x = y) (y : Y) :
    present p y ↔ Range e y := by
  rw [present,Option.isSome_iff_exists]
  exact exists_congr (ok y)

end Diameter.Injection
