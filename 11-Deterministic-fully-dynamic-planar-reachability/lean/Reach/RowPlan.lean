module
public import Reach.Scans

@[expose] public section

/-! Data actually passed to the two child calls, and the local
charge including both induced restrictions. -/
namespace Reach.Brush
open Contours Signs Same Gap Prune Publish
variable {n i j k p x y z a b d : Nat} {A B : List (Nat × Nat)}
  {H : Rel Nat} {pos : Nat → Nat} {l : List Arc} {v w : List Nat}

structure Plan where
  decision : Choice
  c : Block
  d : Block
  r : List Nat
  s : List Nat
  left : List Arc
  right : List Arc

def prepare (l : List Arc) (pos : Nat → Nat) (n : Nat) (v : List Nat) : Plan :=
  let t := pivots l pos v
  let c := emit l pos n v t.p
  let d := emit l pos n v t.q
  let r := child v c d (inner t)
  let s := child v c d (outer t)
  ⟨t,c,d,r,s,restrictTo l pos r,restrictTo l pos s⟩

def localFee (l : List Arc) (pos : Nat → Nat) (n : Nat) (v : List Nat) (o : Plan) :=
  pivotFee l pos v +
  emitFee l pos n v o.decision.p + emitFee l pos n v o.decision.q +
  2*(o.c.cells.length+o.d.cells.length)+8*v.length+6+
  trimFee l pos o.r + trimFee l pos o.s

def smallFee (l : List Arc) (pos : Nat → Nat) (v : List Nat) :=
  (v.map (fun i => rExpense l (allAt pos [i]) + v.length + 2)).sum

theorem small_cost (l pos) (s : v.length < 4) :
    smallFee l pos v ≤ 100*(l.length+v.length) := by
  have w (i : Nat) :
      rExpense l (allAt pos [i]) + v.length + 2 ≤ 5*l.length+7 := by
    have u := (retrieve l (startsAt pos [i])).1
    simp only [allAt,List.length_map,List.length_cons,List.length_nil] at *
    omega
  have sum (L : List Nat) :
      (L.map (fun i => rExpense l (allAt pos [i])+v.length+2)).sum ≤ L.length*(5*l.length+7) := by
    induction L with
    | nil => simp
    | cons x t ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      have := w x; omega
  have := sum v
  have := Nat.mul_le_mul_right (5*l.length) (show v.length ≤ 3 by omega)
  rw [Nat.mul_add] at *
  unfold smallFee; omega

theorem local_cost (l pos) (q : Ordered n v) (b : 4 ≤ v.length) {o : Plan}
    (c : o.c.cells.length ≤ v.length) (d : o.d.cells.length ≤ v.length)
    (s : o.r.length+o.s.length ≤ v.length) :
    localFee l pos n v o ≤ 100*(l.length+v.length) := by
  have := pivot_cost l pos v
  have := emit_cost l pos o.decision.p q
  have := emit_cost l pos o.decision.q q
  have := trim_cost l pos o.r
  have := trim_cost l pos o.s
  unfold localFee
  omega

end Reach.Brush
