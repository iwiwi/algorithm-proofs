module

public import Diameter.CompareMap

@[expose] public section

namespace Diameter.Probe

open Planar.QCircuit Planar.Target Planar.QFace

variable {V D F : Type} {A : Layout V D} {face : D → F} {n h f m : Nat}

theorem even (A : Layout V D) (c : D) (j : Nat) :
    visit (advance A) (.fromX c) (2*j) = .fromX (visit A.next c j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.mul_succ,visit,visit,ih];rfl

theorem twice {c d : D} (p : Along A.next c d) :
    offset (advance A) (.fromX c) (.fromX d) = 2 * offset A.next c d := by
  have q := offset_ok (rim p)
  apply Nat.le_antisymm
  · apply q.2;rw [even,(offset_ok p).1]
  have h := q.1
  generalize e : offset (advance A) (.fromX c) (.fromX d) = k at h ⊢
  by_cases r : k = 2*(k/2)
  · let a := k/2
    have m : k = 2*a := r
    rw [m,even] at h
    have := (offset_ok p).2 a (Dart.fromX.inj h)
    omega
  let a := k/2
  have m : k = 2*a+1 := by unfold a;omega
  rw [m,visit,even] at h
  contradiction

def listing (ok : A.Valid face) (L : A.Listing face m) :
    (map A).Listing (tile face) m where
  first := .fromX L.first
  atD i := .fromX (L.atD i)
  same i hi := congrArg Sum.inl (L.same i hi)
  later i j lt hj := by
    rw [next ok,twice (L.along ok (Nat.lt_trans lt hj)),twice (L.along ok hj)]
    exact Nat.mul_lt_mul_of_pos_left (L.later i j lt hj) (by decide)

end Diameter.Probe
