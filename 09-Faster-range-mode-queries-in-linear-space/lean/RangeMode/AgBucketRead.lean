module

public import RangeMode.AgBucketTable

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Digits

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {a : I → Band.Params} {A : I → List Nat} {z : ∀ i, Geometry (a i)}
  {l j c x k : I → Nat} {r : Bool}

structure IndexedSide (e : Env I) (a : I → Band.Params) (A : I → List Nat)
    (z : ∀ i, Geometry (a i)) (rev : Bool) : Prop extends Directed e a A z rev where
  buckets : Cached e (fun i => bucketLength (z i))
    (fun i => bucketTable (z i) (A i) rev)

theorem IndexedSide.pull (h : IndexedSide e a A z r) (hf : Refines e g f) :
    IndexedSide g (fun i => a (f i)) (fun i => A (f i)) (fun i => z (f i)) r :=
  ⟨h.toDirected.pull hf,h.buckets.pull hf⟩

theorem IndexedSide.bin (h : IndexedSide e a A z r)
    (hl : Know e l) (hi : ∀ i, l i<(a i).screen.delay)
    (hj : Know e j) (hj' : ∀ i, j i<(a i).w) (hc : Know e c) (hu : ∀ i, c i<slots (a i))
    (hx : Know e x) (hx' : ∀ i, x i<(a i).G) (hk : Know e k) (hk' : ∀ i, k i<(z i).grid.D) :
    Know e (fun i => Sweep.bucket (z i).grid.D (z i).bucket (bucketF (z i) (A i) r (x i)
      ((((z i).grid.z r).row ((a i).common.P (A i)) (l i)).ref (j i) (c i))) (k i)) := by
  have hd := h.D.addr
  have hg := h.G.addr.mul hd h.room
  have hs := h.slots.addr.mul hg h.room
  have hw := h.w.addr.mul hs h.room
  have h₀ := hx.addr.pair hk.addr hd h.room
  have h₁ := hc.addr.pair h₀ hg h.room
  have h₂ := hj.addr.pair h₁ hs h.room
  have h₃ := hl.addr.pair h₂ hw h.room
  have a₀ i := pair_lt (hx' i) (hk' i)
  have a₁ i := pair_lt (hu i) (a₀ i)
  have a₂ i := pair_lt (hj' i) (a₁ i)
  have a₃ i := pair_lt (hi i) (a₂ i)
  apply (h.buckets.atAddress h₃ a₃).pos.congr
  intro i
  rw [bucketTable,pack,pair_fst (a₂ i),pair_snd (a₂ i),
    bucketStep,pack,pair_fst (a₁ i),pair_snd (a₁ i),
    bucketSlots,pack,pair_fst (a₀ i),pair_snd (a₀ i),
    bucketList,pack,pair_fst (hk' i),pair_snd (hk' i)]
  rfl

theorem lane_slot (a : Band.Params) (c j : Nat) :
    Packed.lane a.zone.base c j / a.w^2<slots a :=
  (Nat.div_lt_iff_lt_mul (Nat.pow_pos a.wp)).mpr
    (Nat.mod_lt _ (Nat.mul_pos (slots_pos _) (Nat.pow_pos a.wp)))

theorem Scalars.laneAt (h : Scalars e a) (hc : Know e c) (hj : Know e j)
    (hj' : ∀ i, j i<(a i).w) :
    Eval e (fun i => Packed.lane (a i).zone.base (c i) (j i)) (fun i => (a i).Z) :=
  ((hc.digitQuot h.patternBase hj h.room).mod (h.patternBase.eval _)).mono
    (fun i => Nat.le_trans (Nat.le_of_lt (hj' i)) (w_Z _))

end RangeMode.AG
