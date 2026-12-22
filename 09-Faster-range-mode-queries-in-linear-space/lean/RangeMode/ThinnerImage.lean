module

public import RangeMode.ThinnerSelect

@[expose] public section

namespace RangeMode.Thinner
open Probe Packed Thin Digits Deep Fringe Ladder

namespace Board

def B (s : Board) := s.p.B
def Q (s : Board) := s.p.Q

def jumps (s : Board) (n : Nat) := Jump.words n s.pages s.p.a.b.p.t
def body (s : Board) (A : List Nat) :=
  Positions.words A.length + (s.p.p.d+(s.jumps A.length+(s.z.lc+(s.ls+s.p.words A))))
def header (s : Board) := 4096*(s.p.a.b.p.l+1)^3
def words (s : Board) (A : List Nat) := s.body A+s.header
def write (s : Board) (A : List Nat) :=
  append (Positions.words A.length) (Positions.write A)
    (append s.p.p.d (s.p.p.keyMem A) (append (s.jumps A.length)
      (Jump.writeRows s.Q s.pages s.p.a.b.p.t (s.p.P A))
      (append s.z.lc (s.z.table A) (append s.ls (s.levels A) (s.p.write A)))))

def interior (s : Board) (n : Nat) (m : Mem) (i j : Nat) : Work Best :=
  let y := view m (Positions.words n)
  let keys := s.p.p.keyRead y
  let data := view y s.p.p.d
  let P := Jump.get s.p.p.d s.Q s.pages s.p.a.b.p.t data
  let low := view data (s.jumps n)
  let levels := view low s.z.lc
  let common := view levels s.ls
  Work.charge 128 (s.choose P keys (Positions.read n m) common low levels n i j)

def cost (s : Board) := 128+s.choiceTime

theorem interior_spec {s : Board} {A : List Nat} {mem : Mem} {i j : Nat}
    (hn : A.length < s.Q*s.B) (hm : Agrees (s.body A) mem (s.write A))
    (hij : i ≤ j) (hj : j < s.Q) (hr : j*s.B ≤ A.length) :
    let v := s.interior A.length mem i j
    Opt A (i*s.B) (j*s.B) v.val ∧ v.time ≤ s.cost := by
  have h := right_part (right_part (right_part hm))
  obtain ⟨ho,ht⟩ := choose_ok (s := s) hn (Positions.read_correct (left_part hm))
    (right_part (right_part h)) (left_part h) (left_part (right_part h)) hij hj hr
  have hx : Jump.get s.p.p.d s.Q s.pages s.p.a.b.p.t
      (view (view mem (Positions.words A.length)) s.p.p.d) = s.p.P A :=
    Base.in_mem (p := s.p.p) (A := A) hn s.cells (left_part (right_part (right_part hm)))
  simp only [interior,Base.key_read (left_part (right_part hm)),hx,Work.charge]
  exact ⟨ho,Nat.add_le_add_left ht _⟩

end Board

end RangeMode.Thinner
