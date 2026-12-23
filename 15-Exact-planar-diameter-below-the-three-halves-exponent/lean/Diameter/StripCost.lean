module

public import Diameter.FiniteRange

@[expose] public section

/-!
# Prices of spokes, directions and diagonals
-/

namespace Diameter.Fan

open Planar.QCircuit Multiple

variable {V D B F : Type} {A : Layout V D} {face : D → F} {out : F}
  {m b n h f : Nat} {t : Strip D B m} {E : Int} {w : D → Int} {v : B → Option Int}

def inner : Node V m → Bool
  | .inl _ => true
  | .inr _ => false

def high (m : Nat) (E : Int) := E*m+E

theorem high_le (m : Nat) (p : 0 < E) : E ≤ high m E ∧ E*m ≤ high m E := by
  have := Int.mul_nonneg (Int.le_of_lt p) (Int.natCast_nonneg m)
  unfold high; omega

def spoke (E : Int) (v : B → Option Int) : Arc D B m → Int
  | .up x => (v x).getD (high m E)
  | _ => high m E

def price (A : Layout V D) (t : Strip D B m) (w : D → Int) (E : Int) (v : B → Option Int) :
    Arc D B m → Int
  | .old d => w d
  | .forward _ => E
  | d => spoke E v (t.rev A d)

def site (m : Nat) (pos : 0 < m) (i : Nat) : Node V m := .inr (point pos i)

def entry (m : Nat) (pos : 0 < m) (i : Nat) : Arc D B m := .rim (prior (point pos i))

def location (A : Layout V D) (t : Strip D B m) (x : B) := A.vertex (t.edge x)

variable (p : Proper t A face out) (ok : A.Valid face)
include p

theorem endsAt (x : B) : (t.map A).vertex (t.below x) = .inl (location A t x) := by
  cases h : t.turn (t.back x) with
  | none =>
    simp [Strip.map,Strip.below,h,Strip.head,p.inv.right,location]
  | some i =>
    simp [Strip.map,Strip.below,h,Strip.head,(p.boundary _ _ h).1,p.inv.right,location]

theorem paired (x : B) : t.rev A (t.below x) = .up x := by
  cases h : t.turn (t.back x) with
  | none => simp [Strip.rev,Strip.below,h,p.inv.right]
  | some i => simp [Strip.rev,Strip.below,h,(p.boundary _ _ h).1,p.inv.right]

theorem spoke_price (w : D → Int) (E : Int) (v : B → Option Int) (x : B) :
    price A t w E v (t.below x) = (v x).getD (high m E) := by
  have z := paired p x
  have eq : price A t w E v (t.below x) = spoke E v (t.rev A (t.below x)) := by
    unfold Strip.below
    split <;> rfl
  rw [eq,z];rfl

theorem direct (w : D → Int) (E : Int) (v : B → Option Int) (x : B) {c : Int}
    (q : v x = some c) : network (t.map A) (price A t w E v)
    (.inr (t.owner x)) (.inl (location A t x)) c :=
  ⟨t.below x,by
    change t.head A (t.rev A (t.below x)) = _
    rw [paired p];rfl,endsAt p x,by rw [spoke_price p,q];rfl⟩

omit p in
theorem cost_nonnegative (pos : 0 < E) (c : ∀ x, 0 ≤ w x)
    (prices : ∀ x y, v x = some y → 0 ≤ y) (d : Arc D B m) : 0 ≤ price A t w E v d := by
  have large := Int.le_trans (Int.le_of_lt pos) (high_le m pos).1
  have base (i : Arc D B m) : 0 ≤ spoke E v i := by
    cases i with
    | up x =>
      rw [spoke]
      cases e : v x with
      | none => exact large
      | some a => exact prices _ _ e
    | _ => exact large
  cases d with
  | old d => exact c _
  | forward i => exact Int.le_of_lt pos
  | _ => rw [price] <;> first | exact base _ | simp

omit p in
theorem short_edge (pos : 0 < E) (d : Arc D B m)
    (low : price A t w E v d < E) :
    (∃ u, d = .old u) ∨ ∃ x c, t.rev A d = .up x ∧ v x = some c ∧ price A t w E v d = c := by
  have long := (high_le m pos).1
  have h : (∃ u, d = .old u) ∨ price A t w E v d = spoke E v (t.rev A d) := by
    cases d with
    | old d => exact .inl ⟨_,rfl⟩
    | forward i => exact (Int.lt_irrefl _ low).elim
    | _ => exact .inr rfl
  rcases h with m|h
  · exact .inl m
  rw [h] at low ⊢
  right
  cases e : t.rev A d <;> rw [e] at low <;> try exact (Int.not_lt.mpr long low).elim
  next x =>
    cases q : v x with
    | none => rw [spoke,q] at low;exact (Int.not_lt.mpr long low).elim
    | some c => exact ⟨x,c,rfl,q,by rw [spoke,q];rfl⟩

end Diameter.Fan
