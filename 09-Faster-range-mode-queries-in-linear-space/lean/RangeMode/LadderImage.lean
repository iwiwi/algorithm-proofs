module

public import RangeMode.LadderSelect

@[expose] public section

namespace RangeMode.Ladder
open Probe Packed Thin Digits Deep Fringe

namespace Series

def jumps (s : Series) (n : Nat) := Jump.words n s.pages s.p.b.p.t
def size (s : Series) (n : Nat) :=
  s.p.d+(s.jumps n+(s.p.b.p.G*s.p.B+(s.z.lc+s.ls)))
def write (s : Series) (A : List Nat) :=
  append s.p.d (s.p.keyMem A) (append (s.jumps A.length)
    (Jump.writeRows s.p.b.Q s.pages s.p.b.p.t (s.p.matrix A))
    (append (s.p.b.p.G*s.p.B) (s.p.menus (s.p.matrix A))
      (append s.z.lc (s.z.table A) (s.levels A))))

def answer (s : Series) (a : Positions.Access) (m : Mem) (n i j : Nat) : Work Best :=
  let keys := s.p.keyRead m
  let data := view m s.p.d
  let P := Jump.get s.p.d s.p.b.Q s.pages s.p.b.p.t data
  let menus := view data (s.jumps n)
  let low := view menus (s.p.b.p.G*s.p.B)
  let levels := view low s.z.lc
  Work.charge 128 (s.choose P keys a menus low levels n i j)

theorem answer_ok {s : Series} {A : List Nat} {i j : Nat} {m : Mem} {a : Positions.Access}
    (hn : A.length < s.p.b.Q*s.p.B) (ha : Positions.Correct A a)
    (hm : Agrees (s.size A.length) m (s.write A))
    (hij : i ≤ j) (hj : j < s.p.b.Q) (hr : j*s.p.B ≤ A.length) (hf : high A s.p.B i j ≤ s.F 0) :
    let v := s.answer a m A.length i j
    Opt A (i*s.p.B) (j*s.p.B) v.val ∧ v.time ≤ 128+s.choiceTime := by
  have h := right_part (right_part hm)
  obtain ⟨ho,ht⟩ := choose_ok hn ha (left_part h) (left_part (right_part h))
    (right_part (right_part h)) hij hj hr hf
  simp only [answer,Base.key_read (left_part hm),
    Base.in_mem hn s.cells (left_part (right_part hm)),Work.charge]
  exact ⟨ho,Nat.add_le_add_left ht _⟩

end Series

structure Index where
  s : Series
  z : Deep.Config
  sameB : z.B = s.p.B
  sameQ : z.Q = s.p.b.Q
  sameF : z.F = s.F 0

namespace Index

def B (q : Index) := q.s.p.B
def Q (q : Index) := q.s.p.b.Q
def body (q : Index) (n : Nat) :=
  Positions.words n + (q.z.D+(q.z.highSpace+q.s.size n))
def header (q : Index) := 4096*(q.s.p.b.p.l+1)^3
def words (q : Index) (n : Nat) := q.body n + q.header

def write (q : Index) (A : List Nat) :=
  append (Positions.words A.length) (Positions.write A)
    (append q.z.D (fun k => q.z.keyAt A k)
      (append q.z.highSpace (q.z.highMem (q.z.matrix A)) (q.s.write A)))

def interior (q : Index) (n : Nat) (m : Mem) (i j : Nat) : Work Best :=
  let k := view m (Positions.words n)
  let h := view k q.z.D
  let big := q.z.high k h i j
  Work.charge (128+big.time)
    (if q.z.F < big.val.freq then ⟨big.val,4⟩
     else q.s.answer (Positions.read n m) (view h q.z.highSpace) n i j)

def cost (q : Index) := 1280+q.z.frame.highTime q.B+q.s.choiceTime

theorem big_ok {q : Index} {A : List Nat} {m : Mem} {i j : Nat}
    (hn : A.length < q.Q*q.B) (hm : Agrees (q.body A.length) m (q.write A))
    (hij : i ≤ j) (hj : j < q.Q) :
    let k := view m (Positions.words A.length)
    let h := view k q.z.D
    let big := q.z.high k h i j
    big.time ≤ q.z.frame.highTime q.B+1024 ∧
    Fits (mass A q.B i j) big.val ∧
    max (min q.z.F (high A q.B i j)) big.val.freq = high A q.B i j := by
  let keys := view m (Positions.words A.length)
  have hk : Agrees q.z.D keys (fun k => q.z.keyAt A k) := left_part (right_part hm)
  have hc := left_part (right_part (right_part hm))
  have eqB : q.z.B = q.B := q.sameB
  have eqQ : q.z.Q = q.Q := q.sameQ
  rw [← eqQ] at hj hn
  rw [← eqB] at hn ⊢
  obtain ⟨⟨k,hx,he,hf⟩,ht⟩ := Frame.high_spec (keys := keys) q.z.enabled q.z.tabs
    (Config.counts_actual hn) hc hij hj
  obtain ⟨hfit,hmax⟩ := Config.cap_high hn hij hx
  have he' := he
  simp only [hk k hx.1,Int.toNat_natCast] at he'
  rw [← he',← hf] at hfit
  rw [← hf] at hmax
  exact ⟨ht,hfit,hmax⟩

end Index

end RangeMode.Ladder
