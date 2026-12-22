module

public import RangeMode.AgPick

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Ladder Fringe

variable {I : Type} {e : Env I} {a : I → Band.Params} {A : I → List Nat}
  {l x y j : I → Nat} {m : I → Mem}

def estimate (a : Band.Params) (m : Mem) (x y : Nat) :=
  ((a.level 0).p.seek (a.stack.get m 0) x y).val.freq

set_option maxHeartbeats 400000
theorem QueryRange.estimate (h : QueryRange e a A l x y) (hm : Reader (e.showing l) m)
    (ha : ∀ i, Agrees ((a i).stack.volume (A i)) (m i) ((a i).stack.write (A i))) :
    Eval e (fun i => AG.estimate (a i) (m i) (x i) (y i)) (fun i => (a i).B) :=
  h.seekFreq (j:=fun _ => 0) (m:=fun i => (a i).stack.get (m i) 0) (Know.zero _) (fun _ => Nat.zero_le _) (hm.atIndex h.scalars.levels (Know.zero _))
    (fun i => left_part (Band.Stack.get_ok (s:=(a i).stack) (ha i) (Nat.zero_le _)))

theorem QueryRange.voteAt (h : QueryRange e a A l x y) (hm : Reader (e.showing l) m)
    (ha : ∀ i, Agrees ((a i).stack.volume (A i)) (m i) ((a i).stack.write (A i)))
    (hj : Know (e.showing l) j) (hi : ∀ i, j i≤(a i).u) :
    BestEval e (fun i => (((a i).level (j i)).query ((a i).common.P (A i))
      ((a i).common.p.key (A i)) ((a i).stack.get (m i) (j i)) (x i) (y i)).val)
      (fun i => (a i).B) :=
  h.layer (m:=fun i => (a i).stack.get (m i) (j i)) hj hi (hm.atIndex h.scalars.levels hj)
    (fun i => Band.Stack.get_ok (s:=(a i).stack) (ha i) (hi i))

theorem QueryRange.stack (h : QueryRange e a A l x y) (hm : Reader (e.showing l) m)
    (ha : ∀ i, Agrees ((a i).stack.volume (A i)) (m i) ((a i).stack.write (A i))) :
    BestEval e (fun i => ((a i).stack.choose ((a i).common.P (A i))
      ((a i).common.p.key (A i)) (m i) (x i) (y i)).val) (fun i => (a i).B) := by
  apply BestEval.pin (h.estimate hm ha) l
  intro g hg hz
  have hh := h.pull hg
  have hy (i) : AG.estimate (a i) (m i) (x i) (y i)≤(a i).N :=
    seekBound (a i) (m:=(a i).stack.get (m i) 0) (left_part (Band.Stack.get_ok (s:=(a i).stack) (ha i) (Nat.zero_le _)))
      (h.ord i) (h.high i)
  apply BestEval.pin ((hh.scalars.pick hz hy).pull hh.spare.freeze) l
  intro k hk hj
  have hf := hg.trans hk
  have hc := h.pull hf
  have hb := hm.pull (h.short hf)
  have hv := hc.voteAt hb ha hc.scalars.lastIndex (fun _ => Nat.le_refl _)
  have hu := hc.voteAt hb ha hj (fun i => (Ladder.pick_ok (a i).stack.F
    (2*AG.estimate (a i) (m i) (x i) (y i)) (a i).stack.u).2.1)
  exact hv.better hu

end RangeMode.AG
