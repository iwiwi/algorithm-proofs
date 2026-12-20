module

public import Init

@[expose] public section

/-!
# Worst-case comparisons in Shellsort

Positions and ranks start at zero. Only strict comparisons between keys count.
-/

namespace Shellsort

/-- A reduced table for length `n` is a nonempty strictly decreasing list
of positive gaps below `n`, ending at 1. -/
def Reduced (n : Nat) : List Nat → Prop
  | [] => False
  | [h] => h = 1 ∧ 1 < n
  | h :: j :: hs => 1 < h ∧ h < n ∧ Reduced h (j :: hs)

/-- Distinct keys, represented by their ranks in increasing order of value. -/
def Input (n : Nat) (x : List Nat) : Prop := x.Perm (List.range n)

/-- Insert `x` into an already sorted chain held in reverse order.
A larger predecessor shifts. A smaller predecessor ends the scan and
also costs one comparison. The chain boundary costs nothing. -/
def back (x : Nat) : List Nat → List Nat × Nat
  | [] => ([x], 0)
  | y :: ys =>
    if y > x then
      let r := back x ys
      (y :: r.1, r.2 + 1)
    else (x :: y :: ys, 1)

/-- Insertion sort on one chain. The first result is in forward order. -/
def chain (xs : List Nat) : List Nat × Nat :=
  let s := xs.foldl (fun state x =>
    let r := back x state.1
    (r.1, state.2 + r.2)) (([] : List Nat), 0)
  (s.1.reverse, s.2)

/-- The positions r, r + h, r + 2h, ... below n. -/
def positions (n h r : Nat) : List Nat :=
  (List.range ((n + (h - 1) - r) / h)).map (fun j => r + h * j)

/-- Read the residue class `r` from left to right. -/
def stride (xs : List Nat) (h r : Nat) : List Nat :=
  (positions xs.length h r).map fun i => xs[i]?.getD 0

/-- Sort all chains of gap `h`, interleave them in their original positions,
and sum their comparison counts. The defaults are unused for positive gaps. -/
def pass (xs : List Nat) (h : Nat) : List Nat × Nat :=
  let rows := (List.range h).map fun r => chain (stride xs h r)
  let ys := (List.range xs.length).map fun i =>
    ((rows[i % h]?.getD ([], 0)).1[i / h]?).getD 0
  (ys, (rows.map Prod.snd).sum)

/-- Total cost of executing the fixed list in the given order. -/
def cost (xs : List Nat) : List Nat → Nat
  | [] => 0
  | h :: hs =>
    let r := pass xs h
    r.2 + cost r.1 hs

end Shellsort

namespace Shellsort

/-- At length 48 every reduced table needs at least 418 comparisons on
some permutation. The tables with worst cost at most 418 are exactly
the two displayed, both valid. Thus 418 is the minimum worst cost. -/
theorem optimal48 :
    Reduced 48 [26,9,7,4,1] ∧ Reduced 48 [47,26,9,7,4,1] ∧
    ∀ hs, Reduced 48 hs →
      (∃ xs, Input 48 xs ∧ 418 ≤ cost xs hs) ∧
      ((∀ xs, Input 48 xs → cost xs hs ≤ 418) ↔
        hs = [26,9,7,4,1] ∨ hs = [47,26,9,7,4,1]) := by
  sorry

end Shellsort

