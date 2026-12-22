module

public import RangeMode.ThinnerLevel

@[expose] public section

namespace RangeMode.Thinner
open Probe Packed Thin Digits Deep Fringe Ladder

open RangeMode.Span (better_fits better_freq)
namespace Level
variable {q : Common}

def query (z : Level q) (P : Prefixes) (K : Keys) (m d : Mem) (i j : Nat) : Work Best :=
  let v := z.p.seek d i j
  let a := z.vote P K m d i j i
  let b := z.vote P K m d i j (j-1)
  let c := z.vote P K m d v.val.left v.val.right (v.val.right-1)
  Work.charge (128+v.time) (RangeMode.Span.better a (RangeMode.Span.better b c))

def time (z : Level q) := 168+z.p.seekTime+3*q.time

theorem sufficient {z : Level q} {A : List Nat} {i j : Nat}
    {a b c : Work Best} {v : Work Hit} (h : z.p.Correct A i j v)
    (hl : z.Wins A i j i a) (hr : z.Wins A i j (j-1) b)
    (hc : z.Wins A v.val.left v.val.right (v.val.right-1) c)
    (hF : high A q.B i j ≤ z.F ∨ z.whole = true) (hu : A.length < z.U*high A q.B i j) :
    high A q.B i j ≤ (RangeMode.Span.better a (RangeMode.Span.better b c)).val.freq := by
  rw [better_freq,better_freq]
  rcases hF with hF | hW
  case inr =>
    have hx := hl.exact hu (topKey A (i*q.B) (j*q.B)) rfl (Or.inl hW)
    exact Nat.le_trans hx (Nat.le_max_left _ _)
  have hp : 0 < high A q.B i j := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hu)
  by_cases hh : z.p.inner A i j < high A z.p.B i j
  · obtain ⟨x,hx,he⟩ := Ladder.Span.strict hh
    rw [z.eqB] at hx
    rcases he with h₁ | h₂
    · have := hl.exact hu x hx (Or.inr h₁); omega
    · have := hr.exact hu x hx (Or.inr h₂); omega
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
    have hv := hc.exact (by rw [hh']; exact hu) x (by omega) (Or.inr hg)
    omega

theorem query_ok {z : Level q} {A : List Nat} {i j : Nat} {m d : Mem}
    (hn : A.length < q.Q*q.B) (hij : i ≤ j) (hj : j < q.Q)
    (hm : Agrees (q.words A) m (q.write A)) (hd : Agrees z.words d (z.write A))
    (hF : high A q.B i j ≤ z.F ∨ z.whole = true) (hu : A.length < z.U*high A q.B i j) :
    let v := z.query (q.P A) (q.p.key A) m d i j
    Opt A (i*q.B) (j*q.B) v.val ∧ v.time ≤ z.time := by
  let v := z.p.seek d i j
  let a := z.vote (q.P A) (q.p.key A) m d i j i
  let b := z.vote (q.P A) (q.p.key A) m d i j (j-1)
  let c := z.vote (q.P A) (q.p.key A) m d v.val.left v.val.right (v.val.right-1)
  have hv : z.p.Correct A i j v := Ladder.Span.seek_ok hij (by rw [z.eqQ]; exact hj) (left_part hd)
  have hj' := Nat.lt_of_le_of_lt hv.inside.2.2 hj
  have ha : z.Wins A i j i a := vote_ok hn hij hj (by omega) hm hd
  have hb : z.Wins A i j (j-1) b := vote_ok hn hij hj (by omega) hm hd
  have hc : z.Wins A v.val.left v.val.right (v.val.right-1) c :=
    vote_ok hn hv.inside.2.1 hj' (by omega) hm hd
  have h₁ := sufficient hv ha hb hc hF hu
  have h₂ : Fits (Ladder.mass A q.B i j) (RangeMode.Span.better a (RangeMode.Span.better b c)).val :=
    better_fits ha.fits (better_fits hb.fits
      (Nat.le_trans hc.fits (mass_le hv.inside.1 hv.inside.2.2)))
  refine ⟨⟨h₂,Nat.le_antisymm (Nat.le_trans h₂ (mass_top ..)) h₁⟩,?_⟩
  have ta := ha.time; have tb := hb.time; have tc := hc.time; have th := hv.time
  change 128+v.time+(a.time+(b.time+c.time+20)+20) ≤ _
  unfold time; omega

theorem estimate {z : Level q} {A : List Nat} {i j : Nat} {d : Mem}
    (hij : i ≤ j) (hj : j < q.Q) (hd : Agrees z.words d (z.write A)) :
    let v := z.p.seek d i j
    v.time ≤ z.p.seekTime ∧ v.val.freq ≤ high A q.B i j ∧
      (high A q.B i j ≤ v.val.freq+2*(z.p.u*q.B) ∨ v.val.freq = z.F) := by
  have hj' : j < z.p.Q := by rw [z.eqQ]; exact hj
  have ht := Ladder.Span.seek_ok hij hj' (left_part hd)
  refine ⟨ht.time,?_⟩
  rw [← z.eqB,ht.exact,F]
  have := z.p.bound A i j; omega

end Level

end RangeMode.Thinner
