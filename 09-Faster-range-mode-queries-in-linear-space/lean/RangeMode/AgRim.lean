module

public import RangeMode.AgBestEval

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Probe Packed Deep Fringe Ladder Sweep

variable {I : Type} {e : Env I} {a : I → Band.Params} {A : I → List Nat}
  {l x y j : I → Nat} {m : I → Mem}

theorem Scalars.lastIndex (h : Scalars e a) : Know e (fun i => (a i).u) := h.r.sub h.v

theorem Scalars.stride (h : Scalars e a) (hj : Know e j) :
    Know e (fun i => (a i).stride (j i)) :=
  h.pow (h.r.sub hj) (by intro i; have := (a i).ord; unfold Band.Params.L; omega)

theorem Scalars.cuts (h : Scalars e a) (hj : Know e j) (hle : ∀ i, j i≤(a i).u) :
    Know e (fun i => (a i).cuts (j i)) := by
  apply (h.Q.div (h.stride hj)).congr
  intro i
  rw [← (a i).cut_eq (hle i)]
  exact Nat.mul_div_cancel _ (show 0<(a i).stride (j i) from Nat.pow_pos (by decide))

theorem QueryRange.endpoint (h : QueryRange e a A l x y) (left : Bool) :
    Know (e.showing l) (fun i => Band.Strip.endpoint left (x i) (y i)) := by
  cases left
  · exact h.right
  exact h.left

theorem QueryRange.block (h : QueryRange e a A l x y) (left : Bool) :
    Know (e.showing l) (fun i => Band.Strip.block left (x i) (y i)) := by
  cases left
  · exact h.right.sub h.scalars.room.one
  exact h.left

theorem QueryRange.rim (h : QueryRange e a A l x y)
    (hm : Reader (e.showing l) m)
    (ha : ∀ i, Agrees ((a i).last.size (A i)) (m i) ((a i).last.write (A i)))
    (left : Bool) :
    BestEval e (fun i => ((a i).last.vote ((a i).common.P (A i))
      ((a i).common.p.key (A i)) (m i) left (x i) (y i)).val)
      (fun i => (a i).B) := by
  have hs := h.scalars
  have hc := hs.cuts hs.lastIndex (fun _ => Nat.le_refl _)
  have hr := (h.block left).div (hs.stride hs.lastIndex)
  let r i := Band.Strip.block left (x i) (y i)/(a i).last.p.u
  have hx (i : I) : r i < (a i).last.p.z.q := by
    apply Ladder.Span.covers
    rw [(a i).last.eqQ]
    have := h.high i
    have := h.low i
    cases left <;> simp only [Band.Strip.block,Band.Strip.point,Band.Strip.endpoint] <;>
      split <;> omega
  exact h.common (S:=fun i => (a i).last.select ((a i).common.P (A i)) (r i))
    (hm.move (hc.capProduct hs.screenLists hs.room))
    (hm.move (hr.capProduct hs.screenLists hs.room))
    (fun i => right_part (ha i)) (fun i => (a i).last.small (A i) (r i))
    (fun i => pack_at (left_part (ha i)) (hx i))

end RangeMode.AG
