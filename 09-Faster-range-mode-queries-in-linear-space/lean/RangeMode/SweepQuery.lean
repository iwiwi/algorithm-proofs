module

public import RangeMode.SweepBoard

@[expose] public section

namespace RangeMode.Sweep
open Probe Packed Thin Digits Deep Fringe Ladder

namespace Board

def B (s : Board) := s.p.B
def Q (s : Board) := s.p.Q

def jumps (s : Board) (n : Nat) := Four.words n s.pages s.p.a.b.p.t
def body (s : Board) (A : List Nat) :=
  Positions.words A.length + (s.p.p.d+(s.jumps A.length+(s.z.lc+(s.f.words+s.p.words A))))
def header (s : Board) := 4096*(s.p.a.b.p.l+1)^3
def words (s : Board) (A : List Nat) := s.body A+s.header
def write (s : Board) (A : List Nat) :=
  append (Positions.words A.length) (Positions.write A)
    (append s.p.p.d (s.p.p.keyMem A) (append (s.jumps A.length)
      (Four.writeRows s.Q s.pages s.p.a.b.p.t (s.p.P A))
      (append s.z.lc (s.z.table A) (append s.f.words (s.f.write A) (s.p.write A)))))

def interior (s : Board) (n : Nat) (m : Mem) (i j : Nat) : Work Best :=
  let y := view m (Positions.words n)
  let keys := s.p.p.keyRead y
  let data := view y s.p.p.d
  let P := Four.get s.p.p.d s.Q s.pages s.p.a.b.p.t data
  let low := view data (s.jumps n)
  let levels := view low s.z.lc
  let common := view levels s.f.words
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
  have hx : Four.get s.p.p.d s.Q s.pages s.p.a.b.p.t
      (view (view mem (Positions.words A.length)) s.p.p.d) = s.p.P A :=
    Four.get_eq (Base.rows (p := s.p.p) (A := A) hn) s.cells (s.p.p.extent A) (left_part (right_part (right_part hm)))
  simp only [interior,Base.key_read (left_part (right_part hm)),hx,Work.charge]
  exact ⟨ho,Nat.add_le_add_left ht _⟩

end Board


namespace Board

def time (q : Board) := q.cost+3000*q.B+1000
theorem bp (q : Board) : 0 < q.B := q.p.bp

def query (z : Board) (n : Nat) (mem : Mem) (l r : Nat) : Work Nat :=
  let i := l/z.B+1
  let j := r/z.B
  if i ≤ j then Linear.finish n mem l (i*z.B) (j*z.B) r (z.interior n mem i j)
  else Linear.finish n mem l l l r ⟨⟨0,0⟩,4⟩

theorem finish_spec {A : List Nat} {z : Board} {mem : Mem} {l u v r : Nat}
    (hm : Agrees (z.body A) mem (z.write A))
    (hl : l < r) (hr : r ≤ A.length) (hu : l ≤ u) (huv : u ≤ v) (hv : v ≤ r)
    (hu' : u-l ≤ z.B) (hv' : r-v ≤ z.B)
    {seed : Work Best} (ho : Opt A u v seed.val) (ht : seed.time ≤ z.cost) :
    let out := Linear.finish A.length mem l u v r seed
    Exact A l r out.val ∧ out.time ≤ z.time := by
  obtain ⟨hx,hc⟩ := expand_spec (Positions.read_correct (left_part hm)) hu huv hv hr ho
  have hb := z.bp
  exact ⟨hx.exact hl hr,by dsimp only [Linear.finish,time]; omega⟩

theorem query_spec {A : List Nat} {z : Board} {mem : Mem} {l r : Nat}
    (hn : A.length < z.Q*z.B) (hm : Agrees (z.body A) mem (z.write A))
    (hl : l < r) (hr : r ≤ A.length) :
    let out := z.query A.length mem l r
    Exact A l r out.val ∧ out.time ≤ z.time := by
  let i := l/z.B+1
  let j := r/z.B
  have hj : j < z.Q := (Nat.div_lt_iff_lt_mul z.bp).mpr (by omega)
  have hv : j*z.B ≤ r := Nat.div_mul_le_self _ _
  have hv' : r < j*z.B+z.B := by
    have hm' := Nat.mod_lt r z.bp
    have he := Nat.div_add_mod' r z.B
    dsimp [j]; omega
  have hu : l < i*z.B := by
    have hm' := Nat.mod_lt l z.bp
    have he := Nat.div_add_mod' l z.B
    dsimp [i]; rw [Nat.succ_mul]; omega
  have hu' : i*z.B ≤ l+z.B := by
    dsimp [i]; rw [Nat.succ_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  unfold query
  dsimp only
  split
  · rename_i hij
    change i ≤ j at hij
    obtain ⟨ho,ht⟩ := interior_spec hn hm hij hj (Nat.le_trans hv hr)
    exact finish_spec hm hl hr (Nat.le_of_lt hu) (Nat.mul_le_mul_right _ hij) hv
      (by omega) (by omega) ho ht
  · have hji : j ≤ l/z.B := by dsimp [j]; omega
    have hvj : j*z.B ≤ l := Nat.le_trans (Nat.mul_le_mul_right _ hji) (Nat.div_mul_le_self _ _)
    have ho : Opt A l l ⟨0,0⟩ := ⟨Nat.zero_le _,(empty_peak A (Nat.le_refl _)).symm⟩
    exact finish_spec hm hl hr (Nat.le_refl _) (Nat.le_refl _) (Nat.le_of_lt hl)
      (by omega) (by omega) (seed := ⟨⟨0,0⟩,4⟩) ho (by dsimp only [cost]; omega)



end Board

end RangeMode.Sweep
