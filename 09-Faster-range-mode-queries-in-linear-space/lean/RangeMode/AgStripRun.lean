module

public import RangeMode.AgStripScan

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Probe Packed Deep Fringe Ladder Sweep

variable {I : Type} {e : Env I} {a : I → Band.Params} {A : I → List Nat}
  {z : (i : I) → Band.Strip (a i).common} {l x y : I → Nat} {m : I → Mem}

theorem stripCells (h : CatalogStats e (fun i => (z i).cat)) :
    Addr e (fun i => (z i).cells) :=
  (Addr.literal h.room 4).mul h.words h.room

theorem stripSpace (h : CatalogStats e (fun i => (z i).cat)) :
    Addr e (fun i => (z i).space) :=
  (stripCells h).add (stripCells h) h.room

theorem QueryRange.stripRun (h : QueryRange e a A l x y)
    (hc : CatalogStats (e.showing l) (fun i => (z i).cat))
    (hm : Reader (e.showing l) m)
    (ha : ∀ i, Agrees (z i).space (m i) ((z i).both ((a i).common.P (A i))))
    (hl : ∀ i, clear (a i) (z i) (A i) (x i) (y i)) (left : Bool) :
    Eval e (fun i => ((z i).run (m i)
      (RangeMode.score ((a i).common.P (A i)) (x i) (y i)) left (x i) (y i)).val)
      (fun i => (a i).B) := by
  let b i := if left then m i else view (m i) (z i).cells
  have hb : Reader (e.showing l) b := by
    cases left
    · exact hm.move (stripCells hc)
    exact hm
  have hh i : Agrees (z i).cells (b i) ((z i).side ((a i).common.P (A i)) left) := by
    cases left
    · exact right_part (ha i)
    exact left_part (ha i)
  apply h.toQueryContext.fourRace (w:=fun i => (z i).runOne (m i)
    (RangeMode.score ((a i).common.P (A i)) (x i) (y i)) left (x i) (y i)) h.score
  intro J g f j hf hj hi
  have hs := h.short hf
  have hk := hc.pull hs
  exact (h.pull hf).stripScan (z:=fun i => z (f i)) hk
    ((hb.pull hs).move (hj.addr.mul hk.words hk.room)) left hi
    (fun i => pack_at (hh _) (hi i)) (fun _ => hl _)

theorem QueryRange.stripe (h : QueryRange e a A l x y)
    (hc : CatalogStats (e.showing l) (fun i => (z i).cat))
    (hm : Reader (e.showing l) m)
    (ha : ∀ i, Agrees (z i).fixed (m i) ((z i).filters ((a i).common.P (A i))))
    (hl : ∀ i, clear (a i) (z i) (A i) (x i) (y i)) (left : Bool) :
    Eval e (fun i => ((z i).evaluate ((a i).common.P (A i))
      (m i) left (x i) (y i)).val) (fun i => (a i).B) := by
  have h₀ := hm.move h.scalars.screenWords
  have h₁ := h₀.move (stripSpace hc)
  have h₂ := h₁.move h.scalars.patchSize
  have hx i := Twin.Grid.locate_ok (p:=(z i).grid) (h.hu i) (h.hv i)
    (Twin.Grid.phase_spec (h.uv i) (hl i) false).1 (left_part (right_part (right_part (ha i))))
  have hy i := Twin.Grid.locate_ok (p:=(z i).grid) (h.hv i) (h.hu i)
    (Twin.Grid.phase_spec (h.uv i) (hl i) true).1 (right_part (right_part (right_part (ha i))))
  have hu' i := Ref.Core.thin (Twin.Grid.free (p:=(z i).grid) (hl i))
  have hw := h.stripRun hc h₀ (fun i => left_part (right_part (ha i))) hl left
  have hg := h.filter hm (h.scalars.locate h₁ h.u h.endColumn) (fun i => left_part (ha i))
    (fun i => (z i).grid.patch_small _ false _ _) hx hu'
  have hk := h.filter hm (h.scalars.locate h₂ h.endColumn h.u) (fun i => left_part (ha i))
    (fun i => (z i).grid.patch_small _ true _ _) hy hu'
  have hq := h.score.pull h.spare.freeze
  exact better hq hw (better hq hg hk)

end RangeMode.AG
