module

public import RangeMode.CrossRisk

@[expose] public section

namespace RangeMode.Cross
open Probe Packed Thin Digits Deep

namespace Spec

/-- The actual streaming loop for counting arcs, with two cursors.
The carried pair holds their values immediately after step k-1.
Use two counters and the accumulator in an iterative implementation. -/
def stream (s : Spec) (x y : Strip) (t o n : Nat) : Nat → Work (Cursor × Nat)
  | 0 => ⟨((0,0),0),32⟩
  | k+1 =>
    let r := s.stream x y t o n k
    let q := s.countBox t o n x y r.val.1
    ⟨(s.advance x y r.val.1,r.val.2+q.val),r.time+512+q.time⟩

theorem streamed (s : Spec) (x y : Strip) (t o n k : Nat) :
    let r := s.stream x y t o n k
    r.val.1 = s.pos x y k ∧
    r.val.2 = total n (fun z => total k (s.loss (o+z) t x y)) ∧
    r.time ≤ 32+k*(512+s.boxTime) := by
  induction k with
  | zero => simp [stream,pos,total,total_const]
  | succ k ih =>
    dsimp only at ih
    rw [stream]
    have ht := countBox_time s t o n x y (s.pos x y k)
    simp only [ih.1,ih.2.1,pos]
    exact ⟨trivial,by simp only [countBox_ok,total,total_add],by rw [Nat.succ_mul]; omega⟩

def totalRisk (s : Spec) (x y : Strip) (t o n : Nat) : Work Nat :=
  let r := s.stream x y t o n s.span
  ⟨r.val.2,r.time+32⟩

def costScan (s : Spec) := 64+s.span*(512+s.boxTime)

theorem totalRisk_ok (s : Spec) (x y : Strip) (t o n : Nat) :
    (s.totalRisk x y t o n).val = total n (fun z => s.faults (o+z) t x y) ∧
    (s.totalRisk x y t o n).time ≤ s.costScan := by
  have hh := s.streamed x y t o n s.span
  exact ⟨hh.2.1,by dsimp only [totalRisk,costScan] at *; omega⟩

end Spec

namespace Grid

/-- Before the multiplier is known only the unlabelled fields of
a batch are needed. Zero is a convenient placeholder. -/
def draft (p : Grid) (A : List Nat) := pack p.s.batchSize fun g =>
  p.s.batch 0 (p.s.data A g)

theorem draft_ok {p : Grid} {a : Mem} {A : List Nat} {i : Nat}
    (hm : Agrees p.storeSize a (p.draft A)) (hi : i < p.Q) :
    p.row a i = p.s.rowsOf A i := by
  have h : Agrees p.s.batchSize (p.base a i) (p.s.batch 0 (p.s.data A (i/p.s.w))) :=
    pack_at hm (group_lt hi)
  exact Spec.get_ok (p.s.isSafe A _) h (Nat.mod_lt _ p.s.hw)

def atPair (p : Grid) (m a : Mem) (o n i j : Nat) :=
  let t := p.binary m i j
  Work.charge (64+t.time) (p.s.totalRisk (p.row a i) (p.row a j) t.val o n)

def costPair (p : Grid) := 64+524*p.s.B+p.s.costScan

def across (p : Grid) (m a : Mem) (o r : Nat) :=
  collect p.Q (fun i => collect p.Q (p.atPair m a o (2^r) i))

def costGrid (p : Grid) := 16+p.Q*(16+(16+p.Q*(16+p.costPair)))

theorem across_time (p : Grid) (hf : p.Funded) (m a : Mem) (o r : Nat) :
    (p.across m a o r).time ≤ p.costGrid := by
  apply collect_cost; intro i _
  apply collect_cost; intro j _
  exact Nat.add_le_add (Nat.add_le_add_left (p.binary_cost hf.room m i j) _) (Spec.totalRisk_ok ..).2

theorem across_ok {p : Grid} {A : List Nat} {m a : Mem}
    (hm : Agrees p.cells m (p.memory A)) (ha : Agrees p.storeSize a (p.draft A)) (o r : Nat) :
    (p.across m a o r).val = window (p.s.world p.Q (p.s.rowsOf A) (p.s.target p.F A)) o r := by
  apply collect_eq; intro i hi
  apply collect_eq; intro j hj
  dsimp only [atPair,Work.charge]
  rw [binary_ok hm hi hj,draft_ok ha hi,draft_ok ha hj]
  exact (Spec.totalRisk_ok ..).1

end Grid

end RangeMode.Cross
