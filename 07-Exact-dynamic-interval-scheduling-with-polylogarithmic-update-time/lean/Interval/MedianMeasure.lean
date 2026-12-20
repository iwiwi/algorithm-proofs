module

public import Interval.Balanced

@[expose] public section

/-!
Costs of enumeration and median construction of the occurrence tree.
A tick is one procedure case or one element scanned in a list primitive.
Take, drop and length may each scan the input to their own call.
-/
namespace Interval.OrderedKeys.Tree

variable {τ : Domain}

/-- Reference charge for each call and each left list element copied. -/
def flatScans : Tree τ → Nat
  | .empty => 1
  | .node _ _ l r => 1 + l.flatScans + r.flatScans + l.elements.length

/-- Use cached sizes so measuring list concatenation does not repeat it. -/
def flatTicks : (Tree τ) → Nat
  | .empty => 1
  | .node _ _ l r => 1 + l.flatTicks + r.flatTicks + l.size

def medianTicks : Nat → List (Token τ) → Nat
  | 0, _ => 1
  | _+1, [] => 1
  | d+1, i :: is =>
    let xs := i :: is
    let mid := xs.length / 2
    1 + 4*xs.length +
      match xs.drop mid with
      | [] => 0
      | _ :: rest => medianTicks d (xs.take mid) + medianTicks d rest

variable {d : Nat} {xs : List (Token τ)} {t : Tree τ}

theorem flat_eq (b : t.balanced) : t.flatTicks = t.flatScans := by
  induction t with
  | empty => rfl
  | node _ _ l r il ir =>
    have lb := b.2.2.2.1
    have rb := b.2.2.2.2
    rw [flatTicks,flatScans,il lb,ir rb,lb.length]

theorem flat_le (b : t.balanced) (short : t.height ≤ d) :
    t.flatTicks ≤ 1+(2+d)*t.size := by
  induction t generalizing d with
  | empty => simp [flatTicks, size]
  | node n x l r il ir =>
    rw [height] at short
    obtain ⟨sizeEq,_,_,lb,rb⟩ := b
    cases d with
    | zero => omega
    | succ d =>
      have lt := il lb (d := d) (by omega)
      have rt := ir rb (d := d) (by omega)
      rw [flatTicks, size, sizeEq]
      rw [show 2+d.succ = (2+d)+1 by omega, Nat.add_mul _ 1, Nat.one_mul]
      rw [Nat.mul_add (2+d), Nat.mul_add (2+d), Nat.mul_one]
      omega

theorem median_le (room : xs.length ≤ d) {h : Nat}
    (short : (median d xs).height ≤ h) :
    medianTicks d xs ≤ 1+6*h*xs.length := by
  induction d generalizing xs h with
  | zero => simp [medianTicks]
  | succ d ih =>
    cases xs with
    | nil => simp [medianTicks]
    | cons i is =>
      let xs := i :: is
      let m := xs.length/2
      have lm : (xs.take m).length = m := by
        rw [List.length_take]; unfold m; omega
      have dr : (xs.drop m).length = xs.length - m := List.length_drop
      have pos : 0 < xs.length := Nat.succ_pos _
      change xs.length ≤ d+1 at room
      rw [median] at short
      rw [medianTicks]
      cases e : xs.drop m with
      | nil =>
        rw [e, List.length_nil] at dr
        unfold m at dr
        omega
      | cons y rest =>
        rw [e, List.length_cons] at dr
        have sum : (xs.take m).length+rest.length+1 = xs.length := by unfold m at *; omega
        have em : (i :: is).drop ((i :: is).length/2) = y :: rest := e
        simp only [em] at short ⊢
        change (fork y (median d (xs.take m)) (median d rest)).height ≤ h at short
        rw [fork, height] at short
        change 1+4*xs.length+(medianTicks d (xs.take m)+medianTicks d rest) ≤
          1+6*h*xs.length
        cases h with
        | zero => omega
        | succ h =>
          have il := ih (xs := xs.take m) (h := h) (by omega) (by omega)
          have ir := ih (xs := rest) (h := h) (by omega) (by omega)
          have pay := Nat.mul_le_mul_left (6*h)
            (show (xs.take m).length+rest.length ≤ xs.length by omega)
          rw [Nat.mul_add] at pay
          rw [Nat.mul_succ, Nat.add_mul]
          omega

end Interval.OrderedKeys.Tree
