module

public import RangeMode.AgFilterRun

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin

def siftSpace (a : Band.Params) := 682000000000*a.B
def querySpace (a : Band.Params) := max (probeSpace a) (siftSpace a)

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I} {a : I → Band.Params}
  {A : I → List Nat} {l x y : I → Nat}

theorem Scalars.types (h : Scalars e a) :
    Eval e (fun i => (a i).zone.types) (fun i => (a i).B) := by
  have hp : ∀ i, 0<(a i).zone.base :=
    fun i => Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (a i).wp)
  have hw : Word e (fun i => (a i).zone.types) :=
    h.word (fun i => Nat.lt_of_le_of_lt (a i).patterns (small_z (by decide)))
  have hx : Know e (fun i => (a i).zone.base) :=
    (((h.t.addr.powNat h.room 16).add h.room.one.addr h.room).mul
      (h.w.addr.powNat h.room 2) h.room).know
      (hw.le (fun i => by
        have hh := Nat.pow_le_pow_right (hp i) ((a i).wp : 1≤(a i).w)
        rw [Nat.pow_one] at hh
        exact hh))
  exact (hx.power h.w h.room hp hw).mono (fun i => Nat.le_trans (a i).wt
    (Nat.le_trans (a i).tiny (a i).zB))

structure QueryContext (e : Env I) (a : I → Band.Params) (A : I → List Nat) (l : I → Nat) : Prop where
  guide : Guide e a l
  indexed : Indexing (e.showing l) a A
  spare : Scratch e l (fun i => siftSpace (a i))
  pos : ∀ i, 0<l i
  types : Know (e.showing l) (fun i => (a i).zone.types)

theorem QueryContext.short (h : QueryContext e a A l) (hf : Refines e g f) :
    Refines (e.showing l) (g.showing (fun i => l (f i))) f := h.spare.short hf

theorem QueryContext.pull (h : QueryContext e a A l) (hf : Refines e g f) :
    QueryContext g (fun i => a (f i)) (fun i => A (f i)) (fun i => l (f i)) :=
  ⟨h.guide.pull hf,h.indexed.pull (h.short hf),h.spare.pull hf,fun _ => h.pos _,
    h.types.pull (h.short hf)⟩

theorem QueryContext.scalars (h : QueryContext e a A l) :
    Scalars (e.showing l) a := h.guide.fixed.toScalars

theorem QueryContext.small (h : QueryContext e a A l) (i : I) :
    (A i).length < (a i).common.Q*(a i).common.B := by
  rw [(a i).covered,(a i).QB]; exact h.indexed.small i

theorem QueryContext.mono (h : QueryContext e a A l) (i : I) :
    (a i).core.b.Monotone ((a i).common.P (A i)) :=
  Thinner.Common.mono (q:=(a i).common.env) (h.small i)

structure QueryRange (e : Env I) (a : I → Band.Params) (A : I → List Nat)
    (l x y : I → Nat) : Prop extends QueryContext e a A l where
  left : Know (e.showing l) x
  right : Know (e.showing l) y
  ord : ∀ i, x i≤y i
  high : ∀ i, y i<(a i).common.Q

theorem QueryRange.pull (h : QueryRange e a A l x y) (hf : Refines e g f) :
    QueryRange g (fun i => a (f i)) (fun i => A (f i)) (fun i => l (f i))
      (fun i => x (f i)) (fun i => y (f i)) :=
  ⟨h.toQueryContext.pull hf,h.left.pull (h.short hf),h.right.pull (h.short hf),
    fun _ => h.ord _,fun _ => h.high _⟩

theorem QueryRange.low (h : QueryRange e a A l x y) (i : I) : x i<(a i).common.Q :=
  Nat.lt_of_le_of_lt (h.ord i) (h.high i)

theorem QueryRange.score (h : QueryRange e a A l x y) :
    Instant (e.showing l) (fun i => RangeMode.score ((a i).common.P (A i)) (x i) (y i)) :=
  h.indexed.scoring h.left h.right

theorem query_small (a : Band.Params) : querySpace a ≤ a.N^5 := by
  apply Nat.max_le.mpr
  refine ⟨probe_small a,?_⟩
  have hl : 2^13≤a.N := Nat.pow_le_pow_right (by decide) (large a)
  rw [Nat.pow_succ]
  exact Nat.mul_le_mul (Nat.le_trans (by decide : 682000000000≤(2^13)^4)
    (Nat.pow_le_pow_left hl 4)) (Nat.le_trans a.BQ a.QN)

theorem query_linear (a : Band.Params) :
    querySpace a ≤ (Band.Params.bill a.c + 682000000000)*a.B := by
  rw [Nat.add_mul]
  exact Nat.max_le.mpr ⟨Nat.le_trans (probe_linear a) (Nat.le_add_right ..),Nat.le_add_left ..⟩

theorem Timing.query {u : I → Nat} (h : Timing (e.showing l) a)
    (hd : Scratch e l (fun i => querySpace (a i))) (hl : ∀ i, 0<l i)
    (hi : Indexing (e.showing l) a A)
    (k : ∀ {g : Env I}, Refines e g id → QueryContext g a A l →
      Eval g u (fun i => (a i).B)) : Eval e u (fun i => (a i).B) := by
  apply (h.toScalars.types.pull hd.freeze).pin l
  intro g hg ht
  have ho := hd.short hg
  have hs := hd.pull hg
  exact k hg ⟨⟨h.pull ho,hs.reserve (fun _ => Nat.le_max_left ..)⟩,hi.pull ho,
    hs.reserve (fun _ => Nat.le_max_right ..),hl,ht⟩

theorem QueryRange.dense {m : I → Mem} (h : QueryRange e a A l x y)
    (hm : Reader (e.showing l) m)
    (ha : ∀ i, Agrees (Dense.words (a i).core) (m i)
      (Dense.image (a i).core ((a i).common.P (A i)))) :
    Eval e (fun i => (Dense.query (a i).core ((a i).common.P (A i)) (m i) (x i) (y i)).val)
      (fun i => (a i).B) :=
  h.guide.dense h.indexed hm ha (h.left.pull h.spare.freeze) (h.right.pull h.spare.freeze)
    (fun i => Nat.lt_of_lt_of_eq (h.low i) (a i).eq_q)
    (fun i => Nat.lt_of_lt_of_eq (h.high i) (a i).eq_q)

end RangeMode.AG
