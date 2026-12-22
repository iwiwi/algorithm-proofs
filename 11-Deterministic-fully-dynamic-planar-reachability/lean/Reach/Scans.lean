module
public import Reach.Tiny

@[expose] public section

/-! Meter for the list and stack primitives of single-hole
extraction. Expense is a specification, evaluated separately
from construction. -/
namespace Reach.Brush
open Contours Signs Same Gap Prune Publish
variable {n i j k p x y z a b d : Nat} {A B : List (Nat × Nat)}
  {H : Rel Nat} {pos : Nat → Nat} {l : List Arc} {v w : List Nat}

def sectorFee (l : List Arc) (pos : Nat → Nat) (v : List Nat) (a b : Nat) :=
  rExpense l (seed pos v a b) + 2*v.length

def pivotFee (l : List Arc) (pos : Nat → Nat) (v : List Nat) :=
  let q := v.length/4
  let S := sectorFee l pos v
  S 0 q + S q (2*q) + S (2*q) (3*q) + S (3*q) v.length + 4*v.length

theorem sector_cost (l pos v a b) : sectorFee l pos v a b ≤ 5*l.length + 4*v.length := by
  have := (retrieve l (seed_order pos v a b)).1
  have := seed_count pos v a b
  unfold sectorFee; omega

theorem pivot_cost (l pos v) : pivotFee l pos v ≤ 20*l.length + 20*v.length := by
  let q := v.length/4
  have := sector_cost l pos v 0 q
  have := sector_cost l pos v q (2*q)
  have := sector_cost l pos v (2*q) (3*q)
  have := sector_cost l pos v (3*q) v.length
  dsimp only [pivotFee]
  unfold q at *
  omega

def dfsFee (l : List Arc) (x : Nat) :=
  (Sparse.load l).pushes + (Sparse.run l x).spent

def emitFee (l : List Arc) (pos : Nat → Nat) (n : Nat) (v : List Nat) : Option Nat → Nat
  | none => 0
  | some i =>
    let p := point v i
    let B := mask l pos p v
    dfsFee l (pos p) + rangeFee l (targets pos n p B) n + 2*v.length + 5*B.length

theorem emit_cost (l pos u) (ORDER : Ordered n v) :
    emitFee l pos n v u ≤ 1+14*l.length+19*v.length := by
  cases u with
  | none => exact Nat.zero_le _
  | some i =>
    let p := point v i
    let B := mask l pos p v
    have s : B.length ≤ v.length := List.length_filter_le _ _
    have t : dfsFee l (pos p) ≤ 1 + 4*l.length := (Sparse.checked _ _).1
    have y := targets_size pos n p B
    have z := range_bills l (sorted_offsets pos p (mask_order ORDER l pos p)) n
    dsimp only [emitFee]
    unfold B p at *
    omega

def trimFee (l : List Arc) (pos : Nat → Nat) (v : List Nat) :=
  let R := allAt pos v
  expense l R + rExpense l R + v.length + l.length

theorem trim_cost (l pos v) : trimFee l pos v ≤ 10*l.length + 5*v.length := by
  have := (propagate l (startsAt pos v)).1
  have := (retrieve l (startsAt pos v)).1
  simp only [trimFee,allAt,List.length_map] at *
  omega

end Reach.Brush
