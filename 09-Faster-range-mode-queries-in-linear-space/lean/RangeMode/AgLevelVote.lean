module

public import RangeMode.AgSeekEnds

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Fringe Ladder

variable {I : Type} {e : Env I} {x y t : I → Nat} {v : I → Best}

theorem BestEval.casesLE (hx : Know e x) (hy : Know e y)
    (hl : BestEval (e.cut (fun i => x i ≤ y i)) (fun j => v j.val) (fun j => t j.val))
    (hr : BestEval (e.cut (fun i => y i < x i)) (fun j => v j.val) (fun j => t j.val)) :
    BestEval e v t :=
  ⟨Eval.casesLE hx hy hl.key hr.key,Eval.casesLE hx hy hl.freq hr.freq⟩

variable {a : I → Band.Params} {A : I → List Nat} {l j : I → Nat} {m : I → Mem}

theorem QueryRange.levelVote (h : QueryRange e a A l x y)
    (hj : Know (e.showing l) j) (hm : Reader (e.showing l) m)
    (ha : ∀ i, Agrees (((a i).level (j i)).size (A i)) (m i)
      (((a i).level (j i)).write (A i))) (left : Bool) :
    BestEval e (fun i => (((a i).level (j i)).vote ((a i).common.P (A i))
      ((a i).common.p.key (A i)) (m i) left (x i) (y i)).val)
      (fun i => (a i).B) := by
  apply BestEval.casesLE (h.scalars.lastIndex.pull h.spare.freeze) (hj.pull h.spare.freeze)
  · let P i := (a i).u≤j i
    have hf := e.on_refines (Subtype.val : Subtype P → I)
    have he (i : Subtype P) : (a i.val).level (j i.val)=(a i.val).last.layer := by
      rw [Band.Params.level,dite_eq_right (Nat.not_lt.mpr i.property)]
    apply ((h.pull hf).rim (hm.pull (h.short hf)) (fun i => by
      have hh := ha i.val
      rw [he i] at hh
      exact hh) left).congr
    intro i; rw [he i]; rfl
  let P i := j i<(a i).u
  have hf := e.on_refines (Subtype.val : Subtype P → I)
  have hs := h.short hf
  have hg := h.pull hf
  let z (i : Subtype P) := (a i.val).strip (j i.val) i.property
  have he (i : Subtype P) : (a i.val).level (j i.val)=(z i).layer := by
    rw [Band.Params.level,dite_eq_left i.property]
  have hc := hg.toQueryContext.catalog (hj.pull hs) (fun i => i.property)
  apply (hg.stripVote (z:=z) hc (hm.pull hs) (fun i => by
    have hh := ha i.val
    rw [he i] at hh
    exact hh) left).congr
  intro i; rw [he i]; rfl

theorem QueryRange.seekFreq (h : QueryRange e a A l x y)
    (hj : Know (e.showing l) j) (hi : ∀ i, j i≤(a i).u)
    (hm : Reader (e.showing l) m)
    (ha : ∀ i, Agrees ((a i).level (j i)).p.z.lc (m i)
      (((a i).level (j i)).p.z.table (A i))) :
    Eval e (fun i => (((a i).level (j i)).p.seek (m i) (x i) (y i)).val.freq)
      (fun i => (a i).B) := by
  have hh := findFreq (h.scalars.path hj hi) (h.scalars.levelStride hj hi) hm h.left h.right ha
    (fun i => by rw [Band.Layer.eqQ]; exact h.low _) (fun i => by rw [Band.Layer.eqQ]; exact h.high _)
  apply (hh.pull h.spare.freeze).mono
  intro i
  change ((a i).level (j i)).p.z.h+1≤_
  rw [levelCourse _ _ (hi i)]
  change (a i).q-(a i).v-(a i).r-2*j i+1≤_
  have := (a i).room; omega

end RangeMode.AG
