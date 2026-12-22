module

public import RangeMode.AgSlimWork

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Bulk Rule Digits

structure Suitable (a : Band.Params) (T : Tile) : Prop where
  M : T.M=count a.H.m
  D : T.D=2
  R : T.R≤2^(a.c.x+a.c.y)

theorem left_tile (a : Band.Params) : Suitable a (left a.H.m) :=
  ⟨rfl,rfl,Nat.le_trans (Nat.le_of_eq a.c.hr) (Nat.pow_le_pow_right (by decide)
    (Nat.le_add_right ..))⟩

theorem right_tile (a : Band.Params) : Suitable a (right a.H.m) :=
  ⟨rfl,rfl,Nat.le_trans (Nat.le_of_eq a.c.hc) (Nat.pow_le_pow_right (by decide)
    (Nat.le_add_left ..))⟩

theorem Suitable.size {a : Band.Params} {T : Tile} (h : Suitable a T) {j : Nat}
    (hj : j≤a.H.depth) : T.R^j*T.D^j ≤ tileSpan a := by
  rw [← Nat.mul_pow,h.D]
  apply Nat.le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ h.R) _)
  rw [←Nat.pow_succ,←Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hj)

def sample (a : Band.Params) (T : Tile) (X : Matrix) (k j p r : Nat) :=
  if a.Q/T.R^j≤r then 0 else if a.d/T.D^j≤k then 0 else T.chain j p X r k

theorem sample_eq {a : Band.Params} {T : Tile} {X : Matrix} {k j p r : Nat}
    (hr : (r+1)*T.R^j≤a.Q) (hk : (k+1)*T.D^j≤a.d) :
    sample a T X k j p r=T.chain j p X r k := by
  have h : r<a.Q/T.R^j := (Nat.le_div_iff_mul_le (Nat.pow_pos T.hr)).mpr hr
  have u : k<a.d/T.D^j := (Nat.le_div_iff_mul_le (Nat.pow_pos T.hd)).mpr hk
  simp [sample,Nat.not_le_of_lt h,Nat.not_le_of_lt u]

def sampleTime (a : Band.Params) := tileSpan a*a.Z^5

variable {I : Type} {e : Env I} {a : I → Band.Params} {T : Tile}
  {p j r k : I → Nat} {X : I → Matrix}

theorem Scalars.tile (h : Scalars e a) (ht : ∀ i, Suitable (a i) T) : FixedTile e T := by
  refine ⟨h.room,Know.lit _ (h.nat ?_),Know.lit _ (h.nat ?_),Know.lit _ (h.nat ?_)⟩
  · intro i
    have hu := (ht i).size (depth_pos (a i))
    rw [Nat.pow_one,Nat.pow_one] at hu
    exact Nat.le_trans (Nat.le_mul_of_pos_right _ T.hd) (Nat.le_trans hu (tileSpan_small _))
  · intro i; rw [(ht i).D]; exact NN _
  intro i; rw [(ht i).M]; exact count_N _

theorem sample_bound (a : Band.Params) {j : Nat} {T : Tile}
    (h : Suitable a T) (hj : j≤a.H.depth) : rowCost j (T.R^j*T.D^j)≤sampleTime a := by
  have hl : j≤a.Z := Nat.le_trans (Nat.le_succ_of_le hj) (order_Z _)
  have hu : steps j j≤a.Z^3 :=
    Nat.le_trans (steps_le (Nat.le_succ_of_le hj) (Nat.le_succ_of_le hj)) (square_time _)
  exact Nat.le_trans (scale_by a (h.size hj) hu) (Nat.mul_le_mul_left _ (a.power (by decide)))

theorem sample_j (a : Band.Params) {j : Nat} (h : j≤a.H.depth) : j≤sampleTime a :=
  Nat.le_trans (Nat.le_trans (Nat.le_succ_of_le h) (order_Z a))
    (Nat.le_trans (Nat.le_self_pow (by decide : 5≠0) _)
      (Nat.le_mul_of_pos_left _ (tileSpan_pos _)))

theorem Scalars.transform (h : Scalars e a) (ht : ∀ i, Suitable (a i) T)
    (hx : Entries e (fun i => (a i).Q) (fun i => (a i).d) X)
    (hj : Know e j) (hl : ∀ i, j i≤(a i).H.depth)
    (hp : Know e p) (hr : Know e r) (hk : Know e k)
    (hR : Know e (fun i => T.R^j i)) (hD : Know e (fun i => T.D^j i))
    (hb : ∀ i, r i<(a i).Q/T.R^j i) (ha : ∀ i, k i<(a i).d/T.D^j i) :
    RingEval e (fun i => T.chain (j i) (p i) (X i) (r i) (k i))
      (fun i => sampleTime (a i)) := by
  have b := h.tile ht
  have hm := b.M.power hj h.room (fun _ => T.hm) (h.nat (fun i => by
    rw [(ht i).M]
    exact Nat.le_trans (tileSpan_paths _ (hl i)) (tileSpan_small _)))
  apply (hm.mono (fun i => sample_j _ (hl i))).ringLet
  intro g hf hM
  have hg := h.pull hf
  have hu := (b.pull hf).linear ((hp.pull hf).mod hM) (hr.pull hf) (hk.pull hf) (hj.pull hf)
    (hR.pull hf) (hD.pull hf) (hx.pull hf)
    (hg.nat (fun _ => Band.Params.QN _))
    (hg.nat (fun i => Nat.le_trans (a i).dq (a i).QN))
    (hg.nat (fun i => Nat.le_trans ((ht i).size (hl i)) (tileSpan_small _)))
    (fun _ => Nat.mod_lt _ (Nat.pow_pos T.hm))
    (fun i => (Nat.le_div_iff_mul_le (Nat.pow_pos T.hr)).mp (hb i))
    (fun i => (Nat.le_div_iff_mul_le (Nat.pow_pos T.hd)).mp (ha i))
  exact (hu.mono (fun i => sample_bound _ (ht i) (hl i))).congr
    (fun i => by simp only [id_eq,Tile.chain_low])

theorem Scalars.sample (h : Scalars e a) (ht : ∀ i, Suitable (a i) T)
    (hx : Entries e (fun i => (a i).Q) (fun i => (a i).d) X)
    (hj : Know e j) (hl : ∀ i, j i≤(a i).H.depth)
    (hp : Know e p) (hr : Know e r) (hk : Know e k) :
    RingEval e (fun i => AG.sample (a i) T (X i) (k i) (j i) (p i) (r i))
      (fun i => sampleTime (a i)) := by
  have b := h.tile ht
  have hw := h.nat (x:=fun i => T.R^j i*T.D^j i)
    (fun i => Nat.le_trans ((ht i).size (hl i)) (tileSpan_small _))
  have hR := b.R.power hj h.room (fun _ => T.hr)
    (hw.le (fun _ => Nat.le_mul_of_pos_right _ (Nat.pow_pos T.hd)))
  have hD := b.D.power hj h.room (fun _ => T.hd)
    (hw.le (fun _ => Nat.le_mul_of_pos_left _ (Nat.pow_pos T.hr)))
  apply (hR.mono (fun i => sample_j _ (hl i))).ringLet
  intro g hf hu
  apply RingEval.splitLE ((h.Q.pull hf).div hu) (hr.pull hf)
  · apply ((RingKnow.zero _).eval _).congr
    intro i
    have hi : (a i.val).Q/T.R^j i.val≤r i.val := i.property
    rw [AG.sample,ite_eq_left hi]
  have hb := g.on_refines (Subtype.val (p:=fun i => r i<(a i).Q/T.R^j i))
  have hf' := hf.trans hb
  apply ((hD.pull hf').mono (fun i => sample_j _ (hl i.val))).ringLet
  intro g' hg hv
  have ht' := hf'.trans hg
  apply RingEval.splitLE ((h.d.pull ht').div hv) (hk.pull ht')
  · apply ((RingKnow.zero _).eval _).congr
    intro i
    have hi : (a i.val.val).d/T.D^j i.val.val≤k i.val.val := i.property
    rw [AG.sample,ite_eq_right (Nat.not_le_of_lt i.val.property),ite_eq_left hi]
  have he := g'.on_refines (Subtype.val (p:=fun i => k i.val<(a i.val).d/T.D^j i.val))
  have he' := ht'.trans he
  apply ((h.pull he').transform (fun _ => ht _) (hx.pull he') (hj.pull he') (fun _ => hl _)
    (hp.pull he') (hr.pull he') (hk.pull he') (hu.pull ((hb.trans hg).trans he)) (hv.pull he)
    (fun i => i.val.property) (fun i => i.property)).congr
  intro i
  rw [AG.sample,ite_eq_right (Nat.not_le_of_lt i.val.property),ite_eq_right (Nat.not_le_of_lt i.property)]
  rfl

end RangeMode.AG
