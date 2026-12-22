module

public import RangeMode.AgAttempt

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Probe Packed Deep Fringe Ladder Sweep

abbrev col (a : Band.Params) (x : Nat) := a.core.b.anchor x

def safeGrid (a : Band.Params) (A : List Nat) (x y : Nat) :=
  a.grid.lost (a.common.P A) (col a x) (col a y)=false

variable {I : Type} {e : Env I} {a : I → Band.Params} {A : I → List Nat}
  {l x y : I → Nat} {m v b : I → Mem} {S : I → Deep.Mask}

theorem QueryRange.u (h : QueryRange e a A l x y) :
    Know (e.showing l) (fun i => col (a i) (x i)) := h.scalars.anchor h.left

theorem QueryRange.endColumn (h : QueryRange e a A l x y) :
    Know (e.showing l) (fun i => col (a i) (y i)) := h.scalars.anchor h.right

theorem QueryRange.hu (h : QueryRange e a A l x y) (i : I) : col (a i) (x i)<(a i).G :=
  Frame.anchor_lt (h.low i)

theorem QueryRange.hv (h : QueryRange e a A l x y) (i : I) : col (a i) (y i)<(a i).G :=
  Frame.anchor_lt (h.high i)

theorem QueryRange.uv (h : QueryRange e a A l x y) (i : I) :
    col (a i) (x i)≤col (a i) (y i) := Nat.div_le_div_right (h.ord i)

theorem QueryRange.twin (h : QueryRange e a A l x y) (hm : Reader (e.showing l) m)
    (hv' : Reader (e.showing l) v)
    (ha : ∀ i, Agrees (a i).grid.fixed (m i)
      ((a i).grid.filters ((a i).common.P (A i))))
    (hs : ∀ i, (a i).screen.Small (S i))
    (hb : ∀ i, Agrees (a i).screen.listSize (v i) ((a i).screen.codes (S i)))
    (hl : ∀ i, safeGrid (a i) (A i) (x i) (y i)) :
    Eval e (fun i => ((a i).grid.evaluate ((a i).common.P (A i))
      (m i) (v i) (x i) (y i)).val) (fun i => (a i).B) := by
  have h₀ := hm.move h.scalars.screenWords
  have h₁ := h₀.move h.gridWords
  have h₂ := h₁.move h.scalars.patchSize
  have hx i := Twin.Grid.locate_ok (p:=(a i).grid) (h.hu i) (h.hv i)
    (Twin.Grid.phase_spec (h.uv i) (hl i) false).1 (left_part (right_part (right_part (ha i))))
  have hy i := Twin.Grid.locate_ok (p:=(a i).grid) (h.hv i) (h.hu i)
    (Twin.Grid.phase_spec (h.uv i) (hl i) true).1 (right_part (right_part (right_part (ha i))))
  have hu' i := Ref.Core.thin (Twin.Grid.free (p:=(a i).grid) (hl i))
  have hw := h.toQueryContext.desk h₀ h.score h.u h.endColumn (fun i => left_part (right_part (ha i)))
    h.hu h.hv h.uv hl
  have hf := h.filter hm hv' (fun i => left_part (ha i)) hs hb hu'
  have hg := h.filter hm (h.scalars.locate h₁ h.u h.endColumn) (fun i => left_part (ha i))
    (fun i => (a i).grid.patch_small _ false _ _) hx hu'
  have hk := h.filter hm (h.scalars.locate h₂ h.endColumn h.u) (fun i => left_part (ha i))
    (fun i => (a i).grid.patch_small _ true _ _) hy hu'
  have hq := h.score.pull h.spare.freeze
  exact better hq hw (better hq hf (better hq hg hk))

end RangeMode.AG
