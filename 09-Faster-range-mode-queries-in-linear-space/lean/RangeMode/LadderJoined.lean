module

public import RangeMode.LadderLevel

@[expose] public section

namespace RangeMode.Ladder
open Probe Packed Thin Digits Deep Fringe

open RangeMode.Span (better better_fits better_freq)

namespace Level

variable {p : Base}

theorem query_ok {z : Level p} {A : List Nat} {i j : Nat} {mem m : Mem}
    (he : p.b.Enabled) (hn : A.length < p.b.Q*p.B) (hij : i ≤ j) (hj : j < p.b.Q)
    (hm : Agrees (p.b.p.G*p.B) mem (p.menus (p.matrix A)))
    (hw : Agrees z.words m (z.write A)) (hF : high A p.B i j ≤ z.F)
    (hu : A.length < z.U*high A p.B i j) :
    let v := z.query (p.matrix A) (p.key A) mem m i j
    Opt A (i*p.B) (j*p.B) v.val ∧ v.time ≤ z.time := by
  let v := z.s.seek m i j
  let a := p.vote z.L (p.matrix A) (p.key A) mem (z.middle m) i j
  let b := p.vote z.R (p.matrix A) (p.key A) mem (z.last m) i j
  let c := p.vote z.R (p.matrix A) (p.key A) mem (z.last m) v.val.left v.val.right
  have hv : z.s.Correct A i j v := Span.seek_ok hij (by rw [z.eqQ]; exact hj) (left_part hw)
  have ha : p.Wins z.L A i j a := Base.vote_ok z.left he hn hij hj hm (left_part (right_part hw))
  have hb : p.Wins z.R A i j b := Base.vote_ok z.right he hn hij hj hm (right_part (right_part hw))
  have hc : p.Wins z.R A v.val.left v.val.right c :=
    Base.vote_ok z.right he hn hv.inside.2.1 (Nat.lt_of_le_of_lt hv.inside.2.2 hj)
      hm (right_part (right_part hw))
  have h₁ := sufficient (Nat.lt_of_le_of_lt hij hj) hj hv ha hb hc hF hu
  have h₂ : Fits (mass A p.B i j) (better a (better b c)).val :=
    better_fits ha.fits (better_fits hb.fits
      (Nat.le_trans hc.fits (mass_le hv.inside.1 hv.inside.2.2)))
  refine ⟨⟨h₂,Nat.le_antisymm (Nat.le_trans h₂ (mass_top ..)) h₁⟩,?_⟩
  have ta := ha.time; have tb := hb.time; have tc := hc.time; have th := hv.time
  change 128+v.time+(a.time+(b.time+c.time+20)+20) ≤ _
  unfold time; omega

theorem estimate {z : Level p} {A : List Nat} {i j : Nat} {m : Mem}
    (hij : i ≤ j) (hj : j < p.b.Q) (hw : Agrees z.words m (z.write A))
    (hF : high A p.B i j ≤ z.F) :
    let v := z.s.seek m i j
    v.time ≤ z.s.seekTime ∧ v.val.freq ≤ high A p.B i j ∧
      high A p.B i j ≤ v.val.freq+2*(z.s.u*p.B) := by
  have hj' : j < z.s.Q := by rw [z.eqQ]; exact hj
  have ht := (Span.seek_ok hij hj' (left_part hw)).time
  rw [← z.eqB] at hF ⊢
  exact ⟨ht,Span.approx hij hj' (left_part hw) hF⟩

end Level

end RangeMode.Ladder
