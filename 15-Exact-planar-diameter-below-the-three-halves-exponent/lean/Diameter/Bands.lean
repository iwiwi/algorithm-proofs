module

public import Diameter.TriangleSides
public import Diameter.Compact

@[expose] public section

/-!
# One triangle per old corner and one per transition

In a band of the padding the runs of equal parents can have
different lengths. At the last corner of each run put the diagonal
and the triangle incident with the next ring. At the hub there
are no transitions.
-/

namespace Diameter.Padding

open Planar.QCircuit Sides Sides.Side

abbrev Station (D R : Type) := D ⊕ R
abbrev Tile (D R : Type) := Station D R ⊕ R
abbrev Dart (D R : Type) := Incidence (Tile D R)
abbrev Node (V R F : Type) := V ⊕ (R ⊕ F)

structure Bands (D R F : Type) where
  move : Station D R → Station D R
  prev : Station D R → Station D R
  next : R → R
  parent : Station D R → R ⊕ F
  turn : Station D R → Option R
  tail : R → Station D R
  level : Station D R → Nat

namespace Bands

variable {V D R F Z : Type} {A : Layout V D} {face : D → Z}
  {b : Bands D R F} {n h f s : Nat}

structure Sound (b : Bands D R F) (A : Layout V D) : Prop where
  inv : Inverse b.move b.prev
  old : ∀ d, b.move (.inl d) = .inl (A.next d)
  ring : ∀ r, b.move (.inr r) = .inr (b.next r)
  ne : ∀ r, b.next r ≠ r
  distinct : ∀ r, b.parent (.inr r) ≠ .inl r
  still : ∀ x, b.turn x = none → b.parent (b.move x) = b.parent x
  boundary : ∀ x y, b.turn x = some y → b.tail y = x ∧
    b.parent x = .inl y ∧ b.parent (b.move x) = .inl (b.next y)
  last : ∀ y, b.turn (b.tail y) = some y
  hub : ∀ f, ∃ x, b.parent x = .inr f
  flat : ∀ x, b.level (b.move x) = b.level x
  lower : ∀ y, b.level (b.tail y) < b.level (.inr y)

def base (A : Layout V D) : Station D R → Node V R F
  | .inl d => .inl (A.vertex d)
  | .inr r => .inr (.inl r)

def head (A : Layout V D) (b : Bands D R F) : Dart D R → Node V R F
  | (.inl x,one) => base A x
  | (.inl x,two) => base A (b.move x)
  | (.inl x,three) => .inr (b.parent x)
  | (.inr y,one) => .inr (.inl y)
  | (.inr y,two) => base A (b.move (b.tail y))
  | (.inr y,three) => .inr (.inl (b.next y))

def middle (b : Bands D R F) (x : Station D R) : Dart D R :=
  match b.turn x with
  | some y => (.inr y,one)
  | none => (.inl (b.move x),three)

def lastSide (b : Bands D R F) (x : Station D R) : Dart D R :=
  match b.turn (b.prev x) with
  | some y => (.inr y,two)
  | none => (.inl (b.prev x),two)

def pair (A : Layout V D) (b : Bands D R F) : Dart D R → Dart D R
  | (.inl (.inl d),one) => (.inl (.inl (A.rev d)),one)
  | (.inl (.inr y),one) => (.inr y,three)
  | (.inl x,two) => b.middle x
  | (.inl x,three) => b.lastSide x
  | (.inr y,one) => (.inl (b.tail y),two)
  | (.inr y,two) => (.inl (b.move (b.tail y)),three)
  | (.inr y,three) => (.inl (.inr y),one)

namespace Sound

variable (a : Sound b A)
include a

theorem reverse (S : A.Valid face) (d) : pair A b (pair A b d) = d := by
  rcases d with ⟨x|y,i⟩
  · cases i with
    | one =>
      cases x with
      | inl d => simp [pair,S.dual]
      | inr r => rfl
    | two =>
      cases e : b.turn x with
      | some y => simp [pair,middle,e,(a.boundary _ _ e).1]
      | none => simp [pair,middle,e,lastSide,a.inv.left]
    | three =>
      cases e : b.turn (b.prev x) with
      | some y => simp [pair,lastSide,e,(a.boundary _ _ e).1,a.inv.right]
      | none => simp [pair,lastSide,e,middle,a.inv.right]
  cases i <;> simp [pair,middle,lastSide,a.inv.left,a.last]

theorem endpoints (S : A.Valid face) (d) :
    head A b (pair A b d) = head A b (advance d) := by
  rcases d with ⟨x|y,i⟩
  · cases i with
    | one =>
      cases x with
      | inl d => simp [pair,head,advance,succ,a.old,base,Layout.next_vertex S,Layout.End]
      | inr r => simp [pair,head,advance,succ,a.ring,base]
    | two =>
      cases e : b.turn x with
      | some y => simp [pair,middle,head,advance,succ,e,(a.boundary _ _ e).2.1]
      | none => simp [pair,middle,head,advance,succ,e,a.still _ e]
    | three =>
      cases e : b.turn (b.prev x) with
      | some y =>
        simp [pair,lastSide,head,advance,succ,e,(a.boundary _ _ e).1,a.inv.right]
      | none => simp [pair,lastSide,head,advance,succ,e,a.inv.right]
  cases i
  · rfl
  · exact congrArg Sum.inr (a.boundary _ _ (a.last y)).2.2
  rfl

theorem distinct_up (x) : base (R:=R) (F:=F) A x ≠ .inr (b.parent x) := by
  cases x with
  | inl => simp [base]
  | inr r => exact fun e => a.distinct r (Sum.inr.inj e.symm)

theorem distinct_slant (x) : base (R:=R) (F:=F) A (b.move x) ≠ .inr (b.parent x) := by
  have fix (r : R) : b.parent (.inr r) ≠ .inl (b.next r) := by
    cases e : b.turn (.inr r) with
    | none =>
      have q := a.still _ e
      rw [a.ring] at q
      rw [←q]
      exact a.distinct _
    | some y =>
      have q := a.boundary _ _ e
      intro eq
      have h : y = b.next r := Sum.inl.inj (q.2.1.symm.trans eq)
      subst y
      have up := a.lower (b.next r)
      rw [q.1] at up
      have h := a.flat (.inr r)
      rw [a.ring] at h
      omega
  cases x with
  | inl d => simp [a.old,base]
  | inr r => rw [a.ring]; exact fun e => fix r (Sum.inr.inj e.symm)

end Sound
end Bands
end Diameter.Padding
