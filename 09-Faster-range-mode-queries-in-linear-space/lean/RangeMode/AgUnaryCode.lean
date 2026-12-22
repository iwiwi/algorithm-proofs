module

public import RangeMode.AgSumScan

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Unary Probe Packed

theorem chunk_eq (s : Nat) (f : Tape) (w p : Nat) :
    chunk s f w p=Packed.encode 2 w
      (fun i => rank s f (p+i+1)-rank s f (p+i)) := by
  induction w generalizing p with
  | zero => rfl
  | succ w ih =>
    rw [chunk,Packed.encode,ih,Nat.add_zero,Nat.add_comm _ (2*_)]
    simp only [Nat.add_zero,show ∀ i : Nat, p+1+i=p+(i+1) from fun i => by omega]

variable {I : Type} {e : Env I} {s w n p : I → Nat} {v : I → Tape}

theorem unary_rank (he : Room e) (hs : Know e s) (hn : Know e n)
    (hw : Word e (fun i => 2*s i+1))
    (hv : Access e (fun i => s i+1) v (fun _ => 0)) (hr : ∀ i, Row (s i) (v i)) :
    Eval e (fun i => rank (s i) (v i) (n i)) n := by
  apply (sweep (a:=fun i => rank (s i) (v i)) (t:=fun _ => 0) he hn (Know.zero _) _).mono
    (fun i => by simp [steps])
  intro J g f j hf hj hi hk
  apply Know.casesLE hk (hs.pull hf)
  · let P := fun i => rank (s (f i)) (v (f i)) (j i)≤s (f i)
    have hh := hf.trans (g.on_refines (Subtype.val (p:=P)))
    have hu : Know (g.cut P) (fun i => v (f i.val) (rank (s (f i.val)) (v (f i.val)) (j i.val))) :=
      hv.get hh (hk.cut P) (fun i => Nat.lt_succ_of_le i.property)
    have hx := (hk.cut P).add hu ((hw.pull hh).le (fun i => by
      have := i.property
      have := (hr _).small _ i.property
      unfold P at *; omega))
    have hy := (hk.cut P).add (he.one.pull hh) ((hw.pull hh).le (fun i => by
      have := i.property; unfold P at this; omega))
    apply (hx.eqIf (hj.cut P) hy (hk.cut P)).congr
    intro i; rw [rank]; simp only [show rank _ _ _≤_ from i.property,true_and]
  apply (hk.cut _).congr
  intro i; rw [rank]; simp only [Nat.not_le_of_lt i.property,false_and,ite_false]

def unaryCost (w : Nat) := steps w w

theorem unary_chunk (he : Room e) (hs : Know e s) (hw : Know e w)
    (hx : Word e (fun i => 2*s i+1)) (hb : Word e (fun i => 2^w i)) (hl : Word e w)
    (hv : Access e (fun i => s i+1) v (fun _ => 0)) (hr : ∀ i, Row (s i) (v i)) :
    Eval e (fun i => chunk (s i) (v i) (w i) 0) (fun i => unaryCost (w i)) := by
  let digit i j := rank (s i) (v i) (j+1) - rank (s i) (v i) j
  have hp : Access e w digit w := by
    constructor
    intro J g f j hf hj hi
    have ha := unary_rank (he.pull hf) (hs.pull hf) hj (hx.pull hf) (hv.pull hf) (fun _ => hr _)
    have hc := hj.add (he.one.pull hf) ((hl.pull hf).le hi)
    have hd := unary_rank (he.pull hf) (hs.pull hf) hc (hx.pull hf) (hv.pull hf) (fun _ => hr _)
    exact (hd.mono hi).sub (ha.mono (fun i => Nat.le_of_lt (hi i)))
  have hm (i) (j) (_ : j<w i) : digit i j<2 := by
    have := rank_step (s i) (v i) j; unfold digit; omega
  apply (hp.pack he hw he.two hm hb).congr
  intro i
  rw [chunk_eq]; simp only [Nat.zero_add,digit]

end RangeMode.AG
