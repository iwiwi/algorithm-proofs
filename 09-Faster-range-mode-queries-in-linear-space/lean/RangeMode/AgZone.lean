module

public import RangeMode.AgFrontSchedule

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin

/-- The header h holds the length in signed cells. The payload starts
at d. The interval of z zero words starting at d includes all scratch.
The readable source prefix stops at l, even when l < h. -/
structure Zone {I : Type} (e : Env I) (l h d z : I → Nat) : Prop where
  room : Room e
  header : Know (e.showing l) h
  dest : Know (e.showing l) d
  low : ∀ i, (e.a i).lo≤h i
  frozen : ∀ i, l i≤h i
  before : ∀ i, h i<d i
  fit : ∀ i, d i+z i<e.seen i
  blank : ∀ i j, j<z i → e.m i (d i+j)=0

def coded (v : Mem) : Tape := fun j =>
  if j%2=0 then (v (j/2)).natAbs else sign (v (j/2))

def outcome (m : Tape) (h d n : Nat) (v : Mem) :=
  put (paint m d (2*n) (coded v)) h n

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {l h d x y z n s t : I → Nat} {v : I → Mem}

def output (e : Env I) (h d n : I → Nat) (v : I → Mem) :=
  fun i => outcome (e.m i) (h i) (d i) (n i) (v i)

theorem Zone.limit (p : Zone e l h d z) (i : I) : h i<e.seen i :=
  Nat.lt_trans (p.before i) (Nat.lt_of_le_of_lt (Nat.le_add_right ..) (p.fit _))

theorem Zone.visible (p : Zone e l h d z) : ∀ i, l i≤e.seen i :=
  fun i => Nat.le_trans (p.frozen i) (Nat.le_of_lt (p.limit i))

theorem Zone.fixed (p : Zone e l h d z) : Refines (e.showing l) e id :=
  e.showing_refines _ p.visible p.room.mem

theorem Zone.prefix (p : Zone e l h d z) : Room (e.showing l) :=
  p.room.showing p.visible

theorem Zone.shrink (p : Zone e l h d z) (hx : ∀ i, x i≤z i) : Zone e l h d x :=
  ⟨p.room,p.header,p.dest,p.low,p.frozen,p.before,
    fun i => Nat.lt_of_le_of_lt (Nat.add_le_add_left (hx i) _) (p.fit i),
    fun i j hj => p.blank i j (Nat.lt_of_lt_of_le hj (hx i))⟩

theorem Zone.sized (p : Zone e l h d z) (hx : ∀ i, x i≤d i+z i) :
    Word (e.showing l) x := fun i =>
  Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (hx i) (p.fit i)) (p.room.sees i)

theorem Zone.region (p : Zone e l h d z) (nx : Know (e.showing l) x)
    (hx : ∀ i, x i≤z i) : Region e l d x :=
  ⟨p.room,fun i => Nat.le_trans (p.low i) (Nat.le_of_lt (p.before i)),
    fun i => Nat.le_trans (p.frozen i) (Nat.le_of_lt (p.before i)),
    fun i => Nat.le_of_lt ((p.shrink hx).fit i),p.dest,nx⟩

theorem Zone.scratch (p : Zone e l h d z) : Scratch e d z := by
  have hh := p.room.widen (fun i => Nat.le_trans (p.frozen i) (Nat.le_of_lt (p.before i)))
    (fun i => Nat.le_trans (Nat.le_add_right ..) (Nat.le_of_lt (p.fit i)))
  exact ⟨p.room,p.dest.pull hh,fun i => Nat.le_trans (p.low i) (Nat.le_of_lt (p.before i)),
    fun i => Nat.le_of_lt (p.fit i),p.blank⟩

theorem Zone.protect (p : Zone e l h d z) (n : I → Nat) (v : I → Mem) (i : I) :
    EqTo (l i) (output e h d n v i) (e.m i) :=
  (EqTo.after (p.frozen i) _ _).trans
    (paint_prefix (Nat.le_trans (p.frozen i) (Nat.le_of_lt (p.before i))))

theorem Zone.length (p : Zone e l h d z) (n : I → Nat) (v : I → Mem) :
    Know (e.replace (output e h d n v)) n := by
  have hf := e.keep p.visible p.room.mem (p.protect n v)
  exact ((p.room.replace _).load (p.header.pull hf) p.limit).congr
    (by intro i; simp [Env.replace,output,outcome,put])

theorem Zone.next (p : Zone e l h d z) (x : I → Nat) : Zone (e.next x) l h d z :=
  ⟨p.room.pull (e.next_refines _),p.header.next x,p.dest.next x,
    p.low,p.frozen,p.before,p.fit,p.blank⟩

end RangeMode.AG
