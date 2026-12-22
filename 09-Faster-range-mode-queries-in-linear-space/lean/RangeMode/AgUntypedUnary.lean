module

public import RangeMode.AgMenuWrite

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Unary Probe Packed

variable {I : Type} {e : Env I} {s w n p : I → Nat} {v : I → Tape}

theorem rank_general (he : Room e) (hs : Know e s) (hn : Know e n)
    (hw : Word e (fun i => 2*s i+1))
    (hv : Access e (fun i => s i+1) v (fun _ => 0)) :
    Eval e (fun i => rank (s i) (v i) (n i)) n := by
  apply (sweep (a:=fun i => rank (s i) (v i)) (t:=fun _ => 0) he hn (Know.zero _) _).mono
    (fun i => by simp [steps])
  intro J g f j hf hj hi hk
  apply Know.casesLE hk (hs.pull hf)
  · let P := fun i => rank (s (f i)) (v (f i)) (j i)≤s (f i)
    have hh := hf.trans (g.on_refines (Subtype.val (p:=P)))
    have hu : Know (g.cut P) (fun i => v (f i.val) (rank (s (f i.val)) (v (f i.val)) (j i.val))) :=
      hv.get hh (hk.cut P) (fun i => Nat.lt_succ_of_le i.property)
    have hy := (hk.cut P).add (he.one.pull hh) ((hw.pull hh).le (fun i => by
      have := i.property; unfold P at this; omega))
    have hx := (hj.cut P).sub (hk.cut P)
    apply (hx.eqIf hu hy (hk.cut P)).congr
    intro i
    have ht := (rank_bounds (s (f i.val)) (v (f i.val)) (j i.val)).1
    rw [rank]; simp only [show rank _ _ _≤_ from i.property,true_and]
    split <;> split <;> first | rfl | omega
  apply (hk.cut _).congr
  intro i; rw [rank]; simp only [Nat.not_le_of_lt i.property,false_and,ite_false]

theorem chunk_general (he : Room e) (hs : Know e s) (hw : Know e w)
    (hx : Word e (fun i => 2*s i+1)) (hb : Word e (fun i => 2^w i)) (hl : Word e w)
    (hv : Access e (fun i => s i+1) v (fun _ => 0)) :
    Eval e (fun i => chunk (s i) (v i) (w i) 0) (fun i => unaryCost (w i)) := by
  let digit i j := rank (s i) (v i) (j+1) - rank (s i) (v i) j
  have hp : Access e w digit w := by
    constructor
    intro J g f j hf hj hi
    have ha := rank_general (he.pull hf) (hs.pull hf) hj (hx.pull hf) (hv.pull hf)
    have hc := hj.add (he.one.pull hf) ((hl.pull hf).le hi)
    have hd := rank_general (he.pull hf) (hs.pull hf) hc (hx.pull hf) (hv.pull hf)
    exact (hd.mono hi).sub (ha.mono (fun i => Nat.le_of_lt (hi i)))
  have hm (i) (j) (_ : j<w i) : digit i j<2 := by
    have := rank_step (s i) (v i) j; unfold digit; omega
  apply (hp.pack he hw he.two hm hb).congr
  intro i
  rw [chunk_eq]; simp only [Nat.zero_add,digit]

end RangeMode.AG
