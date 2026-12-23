module

public import Diameter.Near.Original

@[expose] public section

/-!
# Replacing a dart pair by a chain with two independently chosen lengths
-/

namespace Diameter.Divide

open Planar.QCircuit Planar.Credit Meter

open Planar.Target

variable {V D F : Type} {m : D → Nat} {A : Layout V D} {face : D → F}
  {d : D} {i j : Nat} {n h f k z : Nat}

/- Each old dart d owns m(d) new vertices on its own end of the
edge. Its first new vertex is nearest to the original head. -/
abbrev Cell (m : D → Nat) := {x : D × Nat // x.2 < m x.1}
abbrev Node (V : Type) (m : D → Nat) := V ⊕ Cell m
abbrev Flag (m : D → Nat) := D ⊕ (Cell m × Bool)

def inward (d : D) (i : Nat) (hi : i ≤ m d) : Flag m :=
  match i with
  | 0 => .inl d
  | j+1 => .inr (⟨(d,j),hi⟩,true)

def outward (d : D) (i : Nat) (hi : i < m d) : Flag m :=
  .inr (⟨(d,i),hi⟩,false)

def atCenter (m : D → Nat) (d : D) := inward d (m d) (Nat.le_refl _)

def other (A : Layout V D) (m : D → Nat) (d : D) (i : Nat) : Flag m :=
  if b : i < m d then outward d i b else atCenter m (A.rev d)

def reverse (A : Layout V D) (m : D → Nat) : Flag m → Flag m
  | .inl d => other A m d 0
  | .inr (c,true) => other A m c.val.1 (c.val.2+1)
  | .inr (c,false) => inward c.val.1 c.val.2 (Nat.le_of_lt c.property)

def edgeMap (A : Layout V D) (m : D → Nat) : Layout (Node V m) (Flag m) where
  vertex
    | .inl d => .inl (A.vertex d)
    | .inr p => .inr p.1
  rev := reverse A m
  rot
    | .inl d => .inl (A.rot d)
    | .inr p => .inr (p.1,!p.2)

def home (A : Layout V D) : Node V m → V
  | .inl v => v
  | .inr c => A.vertex c.val.1

def level : Node V m → Nat
  | .inl _ => 0
  | .inr c => c.val.2+1

def point (A : Layout V D) (d : D) (i : Nat) (hi : i ≤ m d) : Node V m :=
  (edgeMap A m).vertex (inward d i hi)

theorem home_point (b : i ≤ m d) : home A (point A d i b) = A.vertex d := by cases i <;> rfl
theorem at_level (b : i ≤ m d) : level (point A d i b) = i := by cases i <;> rfl

theorem splitFlag (x : Flag m) :
    (∃ d i, ∃ b : i ≤ m d, x = inward d i b) ∨
    (∃ d i, ∃ b : i < m d, x = outward d i b) := by
  rcases x with d|⟨⟨⟨d,i⟩,b⟩,_|_⟩
  · exact .inl ⟨d,0,Nat.zero_le _,rfl⟩
  · exact .inr ⟨d,i,b,rfl⟩
  exact .inl ⟨d,i+1,b,rfl⟩

theorem opposite_in (b : i ≤ m d) :
    (edgeMap A m).rev (inward d i b) = other A m d i := by cases i <;> rfl

theorem within (b : i < m d) (h : i ≤ m d) :
    (edgeMap A m).rev (inward d i h) = outward d i b := by rw [opposite_in,other,dite_eq_left b]

theorem opposite_out (b : i < m d) :
    (edgeMap A m).rev (outward d i b) = inward d i (Nat.le_of_lt b) := rfl

theorem middle (A : Layout V D) (m : D → Nat) (d : D) :
    (edgeMap A m).rev (atCenter m d) = atCenter m (A.rev d) := by
  rw [atCenter,opposite_in,other,dite_eq_right (Nat.lt_irrefl _)]

theorem reverse_twice (q : A.Valid face) (x : Flag m) :
    (edgeMap A m).rev ((edgeMap A m).rev x) = x := by
  rcases splitFlag x with ⟨d,i,b,rfl⟩|⟨d,i,b,rfl⟩
  · rcases Nat.eq_or_lt_of_le b with rfl|l
    · change (edgeMap A m).rev ((edgeMap A m).rev (atCenter m d)) = atCenter m d
      rw [middle,middle,q.dual]
    rw [within l,opposite_out]
  rw [opposite_out,within b]

theorem different (ok : A.Loopless) (m : D → Nat) : (edgeMap A m).Loopless := by
  intro x
  unfold Layout.End
  rcases splitFlag x with ⟨d,i,b,rfl⟩|⟨d,i,b,rfl⟩
  · rcases Nat.eq_or_lt_of_le b with rfl|l
    · change point A d (m d) _ ≠ (edgeMap A m).vertex ((edgeMap A m).rev (atCenter m d))
      rw [middle]
      intro e
      apply ok d
      have a := congrArg (home A) e
      exact (home_point _).symm.trans (a.trans (home_point _))
    rw [within l]
    intro e
    have a := congrArg level e
    change level (point A d i b) = i+1 at a
    rw [at_level] at a
    omega
  rw [opposite_out]
  intro e
  have a := congrArg level e
  change i+1 = level (point A d i _) at a
  rw [at_level] at a
  omega

end Diameter.Divide
