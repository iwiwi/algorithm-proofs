module

public import RangeMode.BandLayer

@[expose] public section

namespace RangeMode.Band
open Probe Packed Thin Digits Deep Fringe Ladder Sweep

open RangeMode.Span (better_fits better_freq)
namespace Layer
variable {q : Common} {z : Layer q}

def F (z : Layer q) := z.p.z.F
def words (z : Layer q) (A : List Nat) := z.p.z.lc+z.size A
def image (z : Layer q) (A : List Nat) :=
  append z.p.z.lc (z.p.z.table A) (z.write A)

def query (z : Layer q) (P : Prefixes) (K : Keys) (d : Mem) (i j : Nat) : Work Best :=
  let m := view d z.p.z.lc
  let v := z.p.seek d i j
  let a := z.vote P K m true i j
  let b := z.vote P K m false i j
  let c := z.vote P K m false v.val.left v.val.right
  Work.charge (256+v.time) (RangeMode.Span.better a (RangeMode.Span.better b c))

def time (z : Layer q) := 296+z.p.seekTime+3*z.charge

def suitable (z : Layer q) (n x : Nat) :=
  n < z.H*x ∨ (n < z.D*x ∧ x ≤ z.F)

theorem sufficient {A : List Nat} {i j : Nat}
    {a b c : Work Best} {v : Work Hit} (h : z.p.Correct A i j v)
    (hl : Wins q.B z.D z.H z.charge z.p A i j i a)
    (hr : Wins q.B z.D z.H z.charge z.p A i j (j-1) b)
    (hc : Wins q.B z.D z.H z.charge z.p A v.val.left v.val.right (v.val.right-1) c)
    (hu : z.suitable A.length (high A q.B i j)) :
    high A q.B i j ≤ (RangeMode.Span.better a (RangeMode.Span.better b c)).val.freq := by
  rw [better_freq,better_freq]
  rcases hu with hh | ⟨hu,hF⟩
  · exact Nat.le_trans (hl.large hh) (Nat.le_max_left _ _)
  have hp : 0 < high A q.B i j := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hu)
  by_cases hh : z.p.inner A i j < high A z.p.B i j
  · obtain ⟨x,hx,he⟩ := Ladder.Span.strict hh
    rw [z.eqB] at hx
    rcases he with h₁ | h₂
    · have := hl.exact hu x hx h₁; omega
    · have := hr.exact hu x hx h₂; omega
  · rw [z.eqB] at hh
    have hf : v.val.freq = high A q.B i j := by
      rw [h.exact]; unfold F at hF
      have ha := (z.p.bound A i j).1
      rw [z.eqB] at ha; omega
    obtain ⟨x,hx,hg⟩ := h.first (by omega)
    rw [z.eqB] at hx
    have hsub := high_le (A := A) (B := q.B) h.inside.1 h.inside.2.2
    have htop := mass_top A q.B v.val.left v.val.right x
    have hh' : high A q.B v.val.left v.val.right = high A q.B i j := by omega
    have hv := hc.exact (by rw [hh']; exact hu) x (by omega) hg
    omega

theorem query_ok {A : List Nat} {i j : Nat} {d : Mem}
    (hn : A.length < q.Q*q.B) (hij : i ≤ j) (hj : j < q.Q)
    (hd : Agrees (z.words A) d (z.image A)) :
    let v := z.query (q.P A) (q.p.key A) d i j
    Fits (Ladder.mass A q.B i j) v.val ∧ v.time ≤ z.time ∧
    (z.suitable A.length (high A q.B i j) → high A q.B i j ≤ v.val.freq) := by
  let v := z.p.seek d i j
  let m := view d z.p.z.lc
  let a := z.vote (q.P A) (q.p.key A) m true i j
  let b := z.vote (q.P A) (q.p.key A) m false i j
  let c := z.vote (q.P A) (q.p.key A) m false v.val.left v.val.right
  have hv : z.p.Correct A i j v := Ladder.Span.seek_ok hij (by rw [z.eqQ]; exact hj) (left_part hd)
  have hj' := Nat.lt_of_le_of_lt hv.inside.2.2 hj
  have ha := z.ok hn hij hj (right_part hd) true
  have hb := z.ok hn hij hj (right_part hd) false
  have hc := z.ok hn hv.inside.2.1 hj' (right_part hd) false
  refine ⟨better_fits ha.fits (better_fits hb.fits
      (Nat.le_trans hc.fits (mass_le hv.inside.1 hv.inside.2.2))),?_,
    sufficient (z := z) hv ha hb hc⟩
  have ta := ha.time_le; have tb := hb.time_le; have tc := hc.time_le; have th := hv.time
  change 256+v.time+(a.time+(b.time+c.time+20)+20) ≤ _
  change a.time ≤ _ at ta
  change b.time ≤ _ at tb
  change c.time ≤ _ at tc
  unfold time; omega

end Layer

end RangeMode.Band
