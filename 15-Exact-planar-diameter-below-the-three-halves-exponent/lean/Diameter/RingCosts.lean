module

public import Diameter.Perimeter

@[expose] public section

namespace Diameter.Padding.Boundary

open Planar.QCircuit CycleRanks

variable {V D F : Type} {A : Layout V D} {face : D → F} {h W : Nat} {w : D → Int}
  (C : Chart A.next face h) (S : A.Valid face) (weight : ∀ d, w d ≤ (W : Int))

abbrev Vertex := Node V (Ring C.len) F

def inner : Ring C.len ⊕ F → V
  | .inl r => name C r.val
  | .inr f => vertex C f 0

def height : Ring C.len ⊕ F → Nat
  | .inl r => r.val.depth
  | .inr f => C.len f/2+1

def rep : Vertex C → V
  | .inl x => x
  | .inr y => inner C y

def ht : Vertex C → Nat
  | .inl _ => 0
  | .inr y => height C y

theorem rep_base (x : Place C) :
    rep C (Bands.base A x) = name C (coord C x) := by
  cases x with
  | inl d => exact (here C d).symm
  | inr r => rfl

theorem ht_base (x : Place C) : ht C (Bands.base A x) = (coord C x).depth := by
  cases x <;> rfl

theorem rise (x : Coord C.len) : height C x.parent = x.depth+1 := by
  rw [Coord.parent]
  split
  · rfl
  next e =>
    unfold Coord.below at e
    change C.len x.face/2+1 = _
    have := x.bound
    omega

include S weight in
theorem radial (x : Coord C.len) : Near (Multiple.network A w) W (name C x)
    (inner C x.parent) (2*(x.depth+1)) := by
  rw [Coord.parent]
  split
  next p =>
    have t : start C (x.up p).val ≤ start C x := start_le _ _
    have q : start C x < start C (x.up p).val + stride (x.depth+1) := start_lt _ _
    have u := stride_le (x.depth+1)
    exact (Near.chain (adjacent C S weight x.face) t (Nat.le_of_lt (small C x))).symm.more
      (by omega)
  next p =>
    unfold Coord.below at p
    have q := small C x
    exact (Near.chain (adjacent C S weight x.face) (Nat.zero_le _) (Nat.le_of_lt q)).symm.more
      (by omega)

def unitCost (x y : Vertex C) := 3*(ht C x+ht C y+1)

def Safe (w : D → Int) (W : Nat) (x y : Vertex C) :=
  ht C x ≤ ht C y+1 ∧ ht C y ≤ ht C x+1 ∧
    Near (Multiple.network A w) W (rep C x) (rep C y) (unitCost C x y)

theorem Safe.flip {x y} (h : Safe C w W x y) : Safe C w W y x := by
  refine ⟨h.2.1,h.1,?_⟩
  have s := h.2.2.symm
  rwa [unitCost,Nat.add_comm (ht C x),←unitCost] at s

include S weight

theorem around (x : Place C) :
    Safe C w W (Bands.base A x) (Bands.base A (move C x)) := by
  simp only [Safe,unitCost,rep_base,ht_base,moves]
  have same : (coord C x).move.depth = (coord C x).depth := rfl
  have u := stride_le (coord C x).depth
  exact ⟨by omega,by omega,(on_ring C S weight _).more (by omega)⟩

theorem climb (x : Place C) :
    Safe C w W (Bands.base A x) (.inr (coord C x).parent) := by
  simp only [Safe,unitCost,rep_base,ht_base]
  simp only [rep,ht,rise]
  exact ⟨by omega,by omega,(radial C S weight _).more (by omega)⟩

theorem slant (x : Place C) :
    Safe C w W (Bands.base A (move C x)) (.inr (coord C x).parent) := by
  simp only [Safe,unitCost,rep_base,ht_base]
  simp only [rep,ht,rise,moves]
  have same : (coord C x).move.depth = (coord C x).depth := rfl
  have u := stride_le (coord C x).depth
  exact ⟨by omega,by omega,((on_ring C S weight _).symm.add
    (radial C S weight _)).more (by omega)⟩

theorem all_sides (pre : Place C → Place C) (d : Dart D (Ring C.len)) :
    Safe C w W (Bands.head A (bands C pre) d)
      (Bands.head A (bands C pre) (Sides.advance d)) := by
  rcases d with ⟨x|y,i⟩
  · cases i with
    | one => exact around C S weight x
    | two => exact slant C S weight x
    | three => exact Safe.flip C (climb C S weight x)
  have t := Coord.change _ _ (Coord.last_turn y)
  let z := atPos C (Coord.tail y)
  have a : coord C z = Coord.tail y := right ..
  cases i with
  | one =>
    have m := Safe.flip C (slant C S weight z)
    rw [a,t.2.1] at m
    exact m
  | two =>
    have m := climb C S weight (move C z)
    rw [moves,a,t.2.2] at m
    exact m
  | three =>
    have m := Safe.flip C (around C S weight (.inr y))
    rw [outer] at m
    exact m

end Diameter.Padding.Boundary
