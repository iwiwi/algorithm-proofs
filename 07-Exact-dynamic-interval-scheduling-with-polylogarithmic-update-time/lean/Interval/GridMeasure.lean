module

public import Interval.FastMachine

@[expose] public section

/-!
Ticks for the directed repair. A local tick is a bounded word-level case
or record action. Eager upper counts charge optional branches of a test.
Range operations follow the actual clipped recursion of both extract and
splice. Point and inverse descents are charged full depth.
-/
namespace Interval.Fast.Meter

open Page (mid)
open Interval.Meter (edges edges_sum boundary)

def spanTicks : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, _ => 1
  | d+1, a, b, p, q =>
    if q < a ∨ b < p ∨ (p ≤ a ∧ b ≤ q) then 1
    else 1 + spanTicks d a (mid a b) p q + spanTicks d (mid a b+1) b p q

theorem span_edges (d a b p q : Nat) :
    spanTicks d a b p q ≤ 1 + 2*(d * edges a b p q) := by
  induction d generalizing a b with
  | zero => simp [spanTicks]
  | succ d ih =>
    rw [spanTicks]
    split
    · exact Nat.le_add_right _ _
    next part =>
      have hm := Page.halves (show a < b by omega)
      have positive : 0 < edges a b p q := by
        unfold edges boundary
        repeat' first | split | omega
      have l := ih a (mid a b)
      have r := ih (mid a b+1) b
      have sum := Nat.mul_le_mul_left d (edges_sum _ _ _ p q hm.1 hm.2)
      rw [Nat.mul_add] at sum
      rw [Nat.succ_mul d]
      omega

theorem span_le (d a b p q : Nat) : spanTicks d a b p q ≤ 1 + 4*d := by
  have := span_edges d a b p q
  have cap : edges a b p q ≤ 2 := by
    unfold edges boundary
    repeat' first | split | omega
  have := Nat.mul_le_mul_left d cap
  omega

def seekTicks (t : Grid) (k z : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | d+1, a, b =>
    if a < b then
      let m := mid a b
      1 + if Beyond k z (t.left.edge.getD ⟨0,m⟩) then seekTicks t.left k z d a m
          else seekTicks t.right k z d (m+1) b
    else 1

theorem seek_le (t : Grid) (k z d a b : Nat) : seekTicks t k z d a b ≤ d+1 := by
  induction d generalizing t a b with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    rw [seekTicks]
    split
    · dsimp only
      split
      · have := ih t.left a (mid a b); omega
      · have := ih t.right (mid a b+1) b; omega
    · omega

def lookTicks : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _ => 1
  | d+1, a, b, x =>
    1 + if x ≤ mid a b then lookTicks d a (mid a b) x else lookTicks d (mid a b+1) b x

theorem look_eq (d a b x : Nat) : lookTicks d a b x = d+1 := by
  induction d generalizing a b with
  | zero => rfl
  | succ d ih => simp [lookTicks, ih, Nat.add_comm]

/-- Seven full-depth descents cover the four endpoint lookups, a
possible probe lookup, and two inverse searches. A revision is also
charged for both old lookups and one old inverse. -/
def decision (d B C : Nat) (l : Grid) (a b : Nat) : Nat :=
  let z := (l.readAt d B a).last
  let w := (l.readAt d B b).last
  10 + 10*(d+1) + spanTicks d 0 B a b + spanTicks d 0 C z w

theorem decision_le (d B C : Nat) (l : Grid) (a b : Nat) :
    decision d B C l a b ≤ 24*(d+1) := by
  have := span_le d 0 B a b
  have := span_le d 0 C (l.readAt d B a).last (l.readAt d B b).last
  simp only [decision]
  omega

def repairTicks (test : DecideRange) (d B C : Nat) (l : Grid) :
    Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | n+1, a, b =>
    3 + decision d B C l a b +
    match test a b with
    | .keep => 0
    | .paint _ => 2*spanTicks d 0 B a b
    | .cut y => 2*spanTicks d 0 B (y+1) b +
        repairTicks test d B C l n a y + repairTicks test d B C l n (y+1) b

theorem repair_le (test : DecideRange) (d B C : Nat) (l : Grid) (n a b : Nat)
    (old : Sheets) (src : Grid) :
    repairTicks test d B C l n a b ≤ 64*(d+1) * (repair test d B old src n a b).visits := by
  induction n generalizing a b with
  | zero => simp only [repairTicks, repair, Nat.mul_one]; omega
  | succ n ih =>
    have := decision_le d B C l a b
    rw [repairTicks, repair]
    cases test a b
    case keep => simp only [Nat.mul_one]; omega
    case paint =>
      have := span_le d 0 B a b
      change 3 + decision d B C l a b + 2 * spanTicks d 0 B a b ≤ _
      simp only [Nat.mul_one]; omega
    case cut y =>
      have := span_le d 0 B (y+1) b
      have left := ih a y
      have right := ih (y+1) b
      change 3 + decision d B C l a b + (2 * spanTicks d 0 B (y+1) b +
        repairTicks test d B C l n a y + repairTicks test d B C l n (y+1) b) ≤ _
      simp only [Nat.mul_add (64*(d+1)), Nat.mul_one]
      omega

def fixTicks (test : DecideRange) (d a h : Nat) (l : Book) : Nat :=
  repairTicks test d (limit d a) (limit d (a+2^h)) l.top.full (limit d a+1) 0 (limit d a)

theorem fix_le (test : DecideRange) (d a h : Nat) (l : Book) (old : Sheets) (src : Grid) :
    fixTicks test d a h l ≤ 64*(d+1)*(fix test d (limit d a) old src).visits :=
  repair_le ..

end Interval.Fast.Meter
