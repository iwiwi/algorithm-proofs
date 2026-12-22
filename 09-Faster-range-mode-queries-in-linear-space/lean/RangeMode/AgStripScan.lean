module

public import RangeMode.AgTintCatalog

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Probe Packed Deep Fringe Ladder Sweep

variable {I : Type} {e : Env I} {a : I → Band.Params} {A : I → List Nat}
  {z : (i : I) → Band.Strip (a i).common} {l x y j v : I → Nat}
  {m : I → Mem}

theorem Scalars.commonQ (h : Scalars e a) :
    Know e (fun i => (a i).common.Q) := h.Q.congr (fun i => (a i).eq_q.symm)

theorem QueryContext.catalog (h : QueryContext e a A l)
    (hj : Know (e.showing l) j) (hi : ∀ i, j i<(a i).u) :
    CatalogStats (e.showing l) (fun i => ((a i).strip (j i) (hi i)).cat) := by
  have hs := h.scalars
  have he := hs.room
  have hc := hs.cuts hj (fun i => Nat.le_of_lt (hi i))
  refine ⟨⟨hs.bins,he.two.mul hj (hs.logWord ?_)⟩,hs.commonQ.capProduct hs.G he,
    (hs.delay.mul h.types.addr he).mul hs.G.addr he,hc.capProduct he.two he⟩
  intro i
  have := hi i
  have := (a i).distance
  have := (a i).ord
  unfold Band.Params.L; omega

theorem QueryRange.routeIndex (h : QueryRange e a A l x y) (left : Bool) :
    Addr (e.showing l) (fun i => Band.Strip.id left (x i) (y i) (a i).common) :=
  (h.scalars.anchor (h.endpoint (!left))).addr.pair (h.endpoint left).addr
    h.scalars.commonQ.addr h.scalars.room

def clear (a : Band.Params) (z : Band.Strip a.common) (A : List Nat) (x y : Nat) :=
  z.grid.lost (a.common.P A) (col a x) (col a y)=false

theorem QueryRange.stripScan (h : QueryRange e a A l x y)
    (hc : CatalogStats (e.showing l) (fun i => (z i).cat))
    (hm : Reader (e.showing l) m)
    (left : Bool) (hv : ∀ i, v i<4)
    (ha : ∀ i, Agrees (z i).cat.words (m i)
      ((z i).cat.write ((z i).family ((a i).common.P (A i)) left (v i))))
    (hl : ∀ i, clear (a i) (z i) (A i) (x i) (y i)) :
    Eval e (fun i => ((z i).scan (m i) left (x i) (y i)
      (RangeMode.score ((a i).common.P (A i)) (x i) (y i))).val) (fun i => (a i).B) := by
  have hh i := Band.Strip.linked (z:=z i) (h.ord i) (h.high i) (hl i) left (v i)
  have ht := hc.run (u:=fun i => (z i).family ((a i).common.P (A i)) left (v i))
    hm (h.routeIndex left) h.score h.spare h.pos
    (fun i => by
      change 5300000000*(z i).bins.B ≤ _
      rw [(z i).eqB']
      exact Nat.mul_le_mul_right _ (by decide : 5300000000≤682000000000))
    ha (fun i => Band.Strip.id_lt (z:=z i) (h.low i) (h.high i)) (fun i => (hh i).1)
    (fun i => (z i).range) (fun i => (z i).register) (fun i => by
      rw [(hh i).2]
      exact Band.Strip.ready (h.mono i) (h.uv i) (hl i) (hv i))
  exact ht.mono (fun i => Nat.le_of_eq (z i).eqB')

end RangeMode.AG
