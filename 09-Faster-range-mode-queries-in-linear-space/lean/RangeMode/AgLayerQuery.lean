module

public import RangeMode.AgLevelVote

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Fringe Ladder

variable {I : Type} {e : Env I} {a : I → Band.Params} {A : I → List Nat}
  {l x y j : I → Nat} {m : I → Mem}

theorem QueryRange.seekSub (h : QueryRange e a A l x y)
    (hj : Know (e.showing l) j) (hi : ∀ i, j i≤(a i).u)
    (hm : Reader (e.showing l) m)
    (ha : ∀ i, Agrees ((a i).level (j i)).p.z.lc (m i)
      (((a i).level (j i)).p.z.table (A i)))
    (hz : Know (e.showing l) (fun i =>
      (((a i).level (j i)).p.seek (m i) (x i) (y i)).val.freq)) :
    QueryRange e a A l
      (fun i => (((a i).level (j i)).p.seek (m i) (x i) (y i)).val.left)
      (fun i => (((a i).level (j i)).p.seek (m i) (x i) (y i)).val.right) := by
  have hy := h.scalars.nat (x:=y) fun i =>
    Nat.le_trans (Nat.le_of_lt (h.high i)) (by rw [(a i).eq_q]; exact (a i).QN)
  have hk i : y i<((a i).level (j i)).p.Q := by rw [Band.Layer.eqQ]; exact h.high _
  have he := findEnds (h.scalars.path hj hi) (h.scalars.levelStride hj hi)
    hm h.left hy ha h.ord hk hz
  have hh i := (Ladder.Span.seek_ok (h.ord i) (hk i) (ha i)).inside
  exact ⟨h.toQueryContext,he.1,he.2,fun i => (hh i).2.1,
    fun i => Nat.lt_of_le_of_lt (hh i).2.2 (h.high i)⟩

theorem QueryRange.layer (h : QueryRange e a A l x y)
    (hj : Know (e.showing l) j) (hi : ∀ i, j i≤(a i).u)
    (hm : Reader (e.showing l) m)
    (ha : ∀ i, Agrees (((a i).level (j i)).words (A i)) (m i)
      (((a i).level (j i)).image (A i))) :
    BestEval e (fun i => (((a i).level (j i)).query ((a i).common.P (A i))
      ((a i).common.p.key (A i)) (m i) (x i) (y i)).val)
      (fun i => (a i).B) := by
  apply BestEval.pin (h.seekFreq hj hi hm (fun i => left_part (ha i))) l
  intro g hf hz
  have hs := h.short hf
  have hh := h.pull hf
  have hu := hh.seekSub (hj.pull hs) hi (hm.pull hs) (fun i => left_part (ha i)) hz
  have hv := (hm.move (h.scalars.path hj hi).lc).pull hs
  have hl := hh.levelVote (hj.pull hs) hv (fun i => right_part (ha i)) true
  have hr := hh.levelVote (hj.pull hs) hv (fun i => right_part (ha i)) false
  have hc := hu.levelVote (hj.pull hs) hv (fun i => right_part (ha i)) false
  exact hl.better (hr.better hc)

end RangeMode.AG
