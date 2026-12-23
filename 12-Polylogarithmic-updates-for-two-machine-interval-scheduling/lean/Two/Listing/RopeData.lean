module
public import Two.Listing.Packed

@[expose] public section

variable {δ : Nat}
namespace Two.Label.Rope

open Machine Cell

/-! A leaf has a null first pointer. An internal node has non-null
outer children and a nullable middle pointer. The rank is needed only
for joining. The search for a solution only inspects pointers and marks. -/

def wrap (s : Rope) (c : Cell) :=
  pair (num s.rank) (pair (mark (peak s.items)) c)

def bytes : Rope → Cell
  | page l => wrap (page l) (pair nil (serial Ticket.cell l))
  | two x y => wrap (two x y) (pair x.bytes (pair nil y.bytes))
  | three x y z => wrap (three x y z) (pair x.bytes (pair y.bytes z.bytes))

def body : Rope → Cell
  | page l => pair nil (serial Ticket.cell l)
  | two x y => pair x.bytes (pair nil y.bytes)
  | three x y z => pair x.bytes (pair y.bytes z.bytes)

theorem layout (s : Rope) : s.bytes = wrap s s.body := by cases s <;> rfl

theorem live (s : Rope) : s.bytes ≠ nil := by rw [layout,wrap]; simp

theorem internal {s : Rope} (p : 0 < s.rank) :
    s.body = pair s.low.bytes (pair (if s.wide then s.mid.bytes else nil) s.high.bytes) := by
  cases s with
  | page => exact False.elim (Nat.lt_irrefl _ p)
  | two | three => rfl

theorem at_page {s : Rope} (p : s.endNode) : s=page s.items := by
  cases s <;> simp [endNode,rank,items] at *

variable {I : Type} {D : Context I} {a b c : I → Rope}

def contents (v : Fast δ D (fun i => (a i).bytes)) : Fast δ D (fun i => (a i).body) := by
  have h := v.eq fun i => layout (a i)
  unfold wrap at h
  exact h.right.right

def readMark (v : Fast δ D (fun i => (a i).bytes)) : Fast δ D (fun i => mark (peak (a i).items)) := by
  have h := v.eq fun i => layout (a i)
  unfold wrap at h
  exact h.right.left

def level (v : Fast δ D (fun i => (a i).bytes)) (q : Poly D (fun i => (a i).rank)) :
    Word δ D (fun i => (a i).rank) := by
  have h := v.eq fun i => layout (a i)
  unfold wrap at h
  exact ⟨h.left,Short.nat q⟩

def children (v : Fast δ D (fun i => (a i).bytes)) (p : ∀ i, 0 < (a i).rank) :
    Fast δ D (fun i => pair (a i).low.bytes (pair
      (if (a i).wide then (a i).mid.bytes else nil) (a i).high.bytes)) :=
  (contents v).eq fun i => internal (p i)

def wideTest (v : Fast δ D (fun i => (a i).bytes)) (p : ∀ i, 0 < (a i).rank) :
    Test δ D (fun i => (a i).wide=true) := by
  refine (Fast.isNil (children v p).right.left).neg.iff ?_
  intro i
  split
  next h => exact iff_of_true (live _) h
  next h => exact iff_of_false (fun e => e rfl) h

def spine (d : Bool) (v : Fast δ D (fun i => (a i).bytes)) (p : ∀ i, 0 < (a i).rank) :
    Fast δ D (fun i => (edge d (a i)).bytes) :=
  by
    cases d
    · exact (children v p).right.right
    · exact (children v p).left

def outer (d : Bool) (v : Fast δ D (fun i => (a i).bytes)) (p : ∀ i, 0 < (a i).rank) :
    Fast δ D (fun i => (other d (a i)).bytes) := by
  cases d
  · exact (children v p).left
  · exact (children v p).right.right

def middle (v : Fast δ D (fun i => (a i).bytes)) (p : ∀ i, 0 < (a i).rank)
    (q : ∀ i, (a i).wide=true) : Fast δ D (fun i => (a i).mid.bytes) :=
  (children v p).right.left.eq (fun i => ite_eq_left (q i))

def twoNode (x : Fast δ D (fun i => (a i).bytes)) (y : Fast δ D (fun i => (b i).bytes))
    (p : Poly D (fun i => (a i).rank)) :
    Fast δ D (fun i => (two (a i) (b i)).bytes) := by
  have z := (level x p).natAdd (m:=fun _ => 1) (Word.int D 1)
  exact (z.read.both ((maxMark (readMark x) (readMark y)).both
    (x.both ((Fast.nil D).both y)))).eq fun i => by rw [bytes,wrap,items,peak_append]; rfl

def threeNode (x : Fast δ D (fun i => (a i).bytes)) (y : Fast δ D (fun i => (b i).bytes))
    (z : Fast δ D (fun i => (c i).bytes)) (p : Poly D (fun i => (a i).rank)) :
    Fast δ D (fun i => (three (a i) (b i) (c i)).bytes) := by
  have w := (level x p).natAdd (m:=fun _ => 1) (Word.int D 1)
  exact (w.read.both ((maxMark (maxMark (readMark x) (readMark y)) (readMark z)).both
    (x.both (y.both z)))).eq fun i => by rw [bytes,wrap,items,peak_append,peak_append]; rfl

def twoD (d : Bool) (x : Fast δ D (fun i => (a i).bytes)) (y : Fast δ D (fun i => (b i).bytes))
    (p : Poly D (fun i => (a i).rank)) (q : Poly D (fun i => (b i).rank)) :
    Fast δ D (fun i => (pairD d (a i) (b i)).bytes) := by
  cases d
  · exact twoNode x y p
  · exact twoNode y x q

def threeD (d : Bool) (x : Fast δ D (fun i => (a i).bytes)) (y : Fast δ D (fun i => (b i).bytes))
    (z : Fast δ D (fun i => (c i).bytes)) (p : Poly D (fun i => (a i).rank))
    (r : Poly D (fun i => (c i).rank)) :
    Fast δ D (fun i => (triD d (a i) (b i) (c i)).bytes) := by
  cases d
  · exact threeNode x y z p
  · exact threeNode z y x r

end Two.Label.Rope
