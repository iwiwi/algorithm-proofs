module

public import RangeMode.LadderVote
public import RangeMode.Handles

@[expose] public section

namespace RangeMode.Ladder
open Probe Packed Thin Digits Deep Fringe

open RangeMode.Span (better better_fits better_freq)

/-- The two sides agree on a scale and share the global prefix index. -/
structure Level (p : Base) where
  s : Span
  L : Subset.Grid
  R : Subset.Grid
  eqB : s.B = p.B
  eqQ : s.Q = p.b.Q
  left : p.Pairing L
  right : p.Pairing R
  sideL : L.p.side = false
  sideR : R.p.side = true
  uL : L.u = s.u
  uR : R.u = s.u
  eqU : R.s.U = L.s.U

namespace Level

variable {p : Base}

def U (z : Level p) := z.L.s.U
def F (z : Level p) := z.s.z.F
def words (z : Level p) := z.s.z.lc+(z.L.words+z.R.words)
def write (z : Level p) (A : List Nat) : Mem :=
  append z.s.z.lc (z.s.z.table A)
    (append z.L.words (z.L.write (p.matrix A)) (z.R.write (p.matrix A)))

def middle (z : Level p) (m : Mem) := view m z.s.z.lc
def last (z : Level p) (m : Mem) := view (z.middle m) z.L.words

theorem left_block {z : Level p} {A : List Nat} {i j x : Nat}
    (hi : i < p.b.Q) (hx : 0 < z.s.block A x i) : p.coversBlock z.L A i j x := by
  unfold Base.coversBlock Gate.Plan.slot
  rw [z.sideL,ite_eq_right (by decide : ¬false = true),Subset.Grid.home_eq (by rw [z.left.frame]; exact hi),
    z.sideL,ite_eq_right (by decide : ¬false = true),z.uL,← z.eqB]
  exact hx

theorem right_block {z : Level p} {A : List Nat} {i j x : Nat}
    (hj : j < p.b.Q) (hx : 0 < z.s.block A x (j-1)) : p.coversBlock z.R A i j x := by
  unfold Base.coversBlock Gate.Plan.slot
  rw [z.sideR,ite_eq_left rfl,Subset.Grid.home_eq (by rw [z.right.frame]; exact hj),
    z.sideR,ite_eq_left rfl,z.uR,← z.eqB]
  exact hx

def query (z : Level p) (P : Prefixes) (K : Keys) (menus m : Mem) (i j : Nat) : Work Best :=
  let v := z.s.seek m i j
  let a := p.vote z.L P K menus (z.middle m) i j
  let b := p.vote z.R P K menus (z.last m) i j
  let c := p.vote z.R P K menus (z.last m) v.val.left v.val.right
  Work.charge (128+v.time) (better a (better b c))

def time (z : Level p) := 168+z.s.seekTime+p.voteTime z.L+2*p.voteTime z.R

theorem sufficient {z : Level p} {A : List Nat} {i j : Nat}
    {a b c : Work Best} {v : Work Hit}
    (hi : i < p.b.Q) (hj : j < p.b.Q) (h : z.s.Correct A i j v)
    (hl : p.Wins z.L A i j a) (hr : p.Wins z.R A i j b)
    (hc : p.Wins z.R A v.val.left v.val.right c)
    (hF : high A p.B i j ≤ z.F) (hu : A.length < z.U*high A p.B i j) :
    high A p.B i j ≤ (better a (better b c)).val.freq := by
  rw [better_freq,better_freq]
  have hp : 0 < high A p.B i j :=
    Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hu)
  by_cases hh : z.s.inner A i j < high A z.s.B i j
  · obtain ⟨x,hx,he⟩ := Span.strict hh
    rw [z.eqB] at hx
    rcases he with h₁ | h₂
    · have := hl.exact hu x hx (left_block hi h₁); omega
    · have := hr.exact (by rw [z.eqU]; exact hu) x hx (right_block hj h₂); omega
  · rw [z.eqB] at hh
    have hf : v.val.freq = high A p.B i j := by
      rw [h.exact]; unfold F at hF
      have ha := (z.s.bound A i j).1
      rw [z.eqB] at ha; omega
    obtain ⟨x,hx,hg⟩ := h.first (by omega)
    rw [z.eqB] at hx
    have hsub := high_le (A := A) (B := p.B) h.inside.1 h.inside.2.2
    have htop := mass_top A p.B v.val.left v.val.right x
    have hh' : high A p.B v.val.left v.val.right = high A p.B i j := by omega
    have hv := hc.exact (by rw [z.eqU,hh']; exact hu) x (by omega)
      (right_block (Nat.lt_of_le_of_lt h.inside.2.2 hj) hg)
    omega

end Level

end RangeMode.Ladder
