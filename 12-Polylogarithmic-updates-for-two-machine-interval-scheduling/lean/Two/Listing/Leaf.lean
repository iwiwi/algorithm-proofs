module

public import Two.Listing.Visits

@[expose] public section

namespace Two.Output
open Label Label.Rope Machine Cell

def Acc.bytes (a : Acc) := pair (mark a.x) (pair (mark a.y) (rawList a.out))

variable {I : Type} {D : Context I} {a : I → Acc} {s : I → Rope} {j : I → Job}

def awake_test (c : Fast 0 D (fun i => (a i).bytes)) (v : Fast 0 D (fun i => (s i).bytes)) :
    Test 0 D (fun i => (a i).awake (s i).items) := by
  unfold Acc.bytes at c
  have m := readMark v
  have b : Test 0 D (fun i => peak (s i).items = 0) :=
    m.isNil.iff fun i => by cases peak (s i).items <;> simp [mark]
  exact b.neg.and ((markLE c.left m).or (markLE c.right.left m))

def read_offer (c : Fast 0 D (fun i => (a i).bytes)) (p : Fast 0 D (fun i => rawJob (j i))) :
    Fast 0 D (fun i => ((a i).offer (j i)).bytes) := by
  have z := c
  unfold Acc.bytes at c
  have l : Fast 0 D (fun i => mark ((j i).l+1)) := (seenStart p).value
  have r : Fast 0 D (fun i => mark ((j i).r+1)) := (seenFinish p).value
  have tail := r.both (p.both c.right.right)
  refine ((markLE c.right.left l).ite (c.left.both tail)
    ((markLE c.left l).ite (c.right.left.both tail) z)).eq ?_
  intro i
  rw [Acc.offer]
  split
  · rfl
  split <;> rfl

def read_ticket {e : I → Ticket} (c : Fast 0 D (fun i => (a i).bytes))
    (t : Fast 0 D (fun i => (e i).cell)) (g : ∀ i, (e i).role < 3) :
    Fast 0 D (fun i => ((a i).feed [e i]).bytes) := by
  have b : Test 0 D (fun i => (e i).role = 1) :=
    (seenTicket t g).role.eqNat (m:=fun _ => 1) (Word.int _ 1)
  unfold Ticket.cell at t
  refine (b.ite (read_offer (j:=fun i => (e i).job) c t.right) c).eq ?_
  intro i
  rw [Acc.cons]
  split <;> rfl

def tag (s : Rope) := if s.rank=0 then nil else s.low.bytes

def leafTest (v : Fast 0 D (fun i => (s i).bytes)) : Test 0 D (fun i => (s i).rank=0) := by
  let tail : Rope → Cell
    | .page t => serial Ticket.cell t
    | .two _ y => pair nil y.bytes
    | .three _ y z => pair y.bytes z.bytes
  have p : Fast 0 D (fun i => pair (tag (s i)) (tail (s i))) :=
    (contents v).eq fun i => by cases s i <;> rfl
  exact (Fast.isNil p.left).iff fun i => by
    unfold tag
    split
    next h => exact iff_of_true rfl h
    next h => exact iff_of_false (live _) h

theorem page_ok {s : Rope} (v : Safe s) (h : s.rank=0) :
    Small s.items ∧ s.items.length ≤ 4 := by
  rw [at_page h] at v
  rcases v with g|e
  · exact g.2
  have : s.items=[] := Rope.page.inj e
  rw [this]
  exact ⟨by intro x k; contradiction,by decide⟩

/-- A leaf contains at most four tickets. The loop still pays for
the exact list traversal and both availability comparisons. -/
def read_leaf (c : Fast 0 D (fun i => (a i).bytes)) (v : Fast 0 D (fun i => (s i).bytes))
    (good : ∀ i, Safe (s i)) (h : ∀ i, (s i).rank=0) :
    Fast 0 D (fun i => ((a i).feed (s i).items).bytes) := by
  let l := fun i => (s i).items
  let acc := fun i t => ((a i).feed t).bytes
  have stream : Stream 0 D (fun _ => 1) l (fun _ => Ticket.cell) := by
    have p : Fast 0 D (fun i => serial Ticket.cell (s i).items) :=
      (show Fast 0 D (fun i => pair nil (serial Ticket.cell (s i).items)) from
        (contents v).eq fun i => by rw [at_page (h i)]; rfl).right
    refine ⟨p,Budget.enough (Poly.fixed D 4) ?_⟩
    intro i
    exact (page_ok (good i) (h i)).2
  refine stream.fold (acc:=acc) c ?_
  have t := foldEnv.item (δ:=0) D l (fun _ => Ticket.cell) acc
  have u := foldEnv.value (δ:=0) D l (fun _ => Ticket.cell) acc
  exact (read_ticket (a:=fun j => (a j.i).feed j.l) u t
    (fun j => (page_ok (good j.i) (h j.i)).1 _ j.mem)).eq fun j => by rw [show acc j.i (j.l ++ [j.x]) =
      ((a j.i).feed (j.l ++ [j.x])).bytes from rfl,Acc.append]

end Two.Output
