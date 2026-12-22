module

public import RangeMode.AgTransitions

@[expose] public section

namespace RangeMode.AG
open Thin Bulk Probe

def productTail (P : Product) (m : Mem) :=
  view (view m (P.A.space P.r)) (P.B.space P.c)

def rawFactor (P : Product) (X Y : Matrix) (m : Mem) := P.read Dense.charge X Y m

theorem negate_mul (b : Bool) (x : Int) :
    x-((bit b : Int)+(bit b : Int))*x = negate b x := by
  cases b <;> simp [bit,negate] <;> omega

variable {I : Type} {e : Env I} {a : I → Band.Params} {q : I → Cursor}
  {l t x y r : I → Nat} {m : I → Mem} {X Y : I → Matrix}

theorem RingEval.negate {b : I → Bool} {v : I → Int} (h : RingEval e v t)
    (hb : Know e (fun i => bit (b i))) :
    RingEval e (fun i => AG.negate (b i) (v i)) t :=
  (h.sub (((hb.residueNat.add hb.residueNat).eval _).mul h)).congr (fun _ => negate_mul ..)

theorem Guide.terminal (h : Guide e a l)
    (f : Factors (e.showing l) (fun i => (a i).H) X Y m)
    (hq : Snap (e.showing l) q) (ok : ∀ i, Cursor.OK (a i).H (q i))
    (done : ∀ i, (q i).t=0 ∨ (q i).s=0) :
    RingEval e (fun i => (q i).unsigned (a i).H (rawFactor (a i).H (X i) (Y i) (m i))
      (productTail (a i).H (m i))) (fun i => leafWork (a i).H) := by
  apply RingEval.splitLE (hq.s.pull h.spare.freeze) (Know.zero e)
  · have hw := h.fixed.wide hq.t (fun i => Nat.lt_succ_of_le (ok i).depth)
    have ha := hq.off.addr.add (hq.i.addr.pair hq.j.addr hw.addr h.fixed.room) h.fixed.room
    have hm := (f.data.table f.read).atAddr ha
    apply (((hm.pull h.spare.freeze).pull (e.on_refines Subtype.val)).residue.eval _).congr
    intro i
    exact (Cursor.memory _ _ _ (Nat.eq_zero_of_le_zero i.property)).symm
  have hf := e.on_refines (Subtype.val (p:=fun i => 0<(q i).s))
  have hu := h.spare.short hf
  have hz (i : {i // 0<(q i).s}) : (q i.val).t=0 := (done i.val).resolve_right (Nat.ne_of_gt i.property)
  have p := hq.pull hu
  have hl := Leaf.mk (P:=fun i => (a i.val).H) p.code p.i p.j
    (fun i => ((ok i.val).unit (hz i)).1) (fun i => ((ok i.val).unit (hz i)).2)
  apply ((f.pull hu).leaf hl (h.room.pull hf) Dense.charge).congr
  intro i
  exact (Cursor.factor _ _ _ (hz i) i.property).symm

def journey (a : Band.Params) := walkCost a+leafWork a.H

theorem Guide.ranked (h : Guide e a l)
    (f : Factors (e.showing l) (fun i => (a i).H) X Y m)
    (hx : Know e x) (hy : Know e y) (hr : Know e r)
    (hi : ∀ i, x i<(a i).H.n) (hj : ∀ i, y i<(a i).H.w)
    (hl : ∀ i, r i<leaves (a i).H.depth (a i).H.s) :
    RingEval e (fun i => (root (a i).H (x i) (y i)).listed (a i).H
      (rawFactor (a i).H (X i) (Y i) (m i)) (productTail (a i).H (m i))
      (a i).H.depth (r i)) (fun i => journey (a i)) := by
  let q := fun i => (root (a i).H (x i) (y i)).putRank (r i)
  have u : Focus e a l q :=
    ⟨h,⟨h.clock.depth,h.clock.shared,Know.zero _,Know.zero _,h.clock.room.one,hx,hy,
      Know.zero _,hr⟩,fun i => Cursor.startOK (shared_small _) (hi i) (hj i) (hl i)⟩
  apply u.walk.consume (s:=fun i => leafWork (a i).H) l
  intro g hf hp
  have hg := h.pull hf
  have ht := hg.terminal (f.pull (h.spare.short hf)) hp
    (fun i => (u.legal i).walk _) (fun i => Cursor.terminal (q i) _ _ (Nat.le_refl _))
  exact ht.negate (b:=fun i => ((q i).walk (a i).H (a i).H.depth).neg) (hp.neg.pull hg.spare.freeze)

def productTime (a : Band.Params) :=
  steps (leaves a.H.depth a.H.s) (journey a)

theorem Guide.run (h : Guide e a l)
    (f : Factors (e.showing l) (fun i => (a i).H) X Y m)
    (hx : Know e x) (hy : Know e y) (hi : ∀ i, x i<(a i).H.n) (hj : ∀ i, y i<(a i).H.w)
    (hn : Know e (fun i => leaves (a i).H.depth (a i).H.s)) :
    RingEval e (fun i => ((a i).H.query Dense.charge (X i) (Y i) (m i) (x i) (y i)).val)
      (fun i => productTime (a i)) := by
  have ht : Values e (fun i => leaves (a i).H.depth (a i).H.s)
      (fun i => (root (a i).H (x i) (y i)).listed (a i).H
        (rawFactor (a i).H (X i) (Y i) (m i)) (productTail (a i).H (m i)) (a i).H.depth)
      (fun i => journey (a i)) := by
    constructor
    intro J g u z hf hz hl
    exact (h.pull hf).ranked (f.pull (h.spare.short hf)) (hx.pull hf) (hy.pull hf) hz
      (fun _ => hi _) (fun _ => hj _) hl
  apply ((ht.sum h.clock.room hn).mono (s:=fun i => productTime (a i)) _).congr
  · intro i; exact sum_descend ..
  intro i
  simp only [total_const,productTime,steps,Nat.mul_succ]; omega

set_option exponentiation.threshold 1024

theorem walk_bound (a : Band.Params) : walkCost a ≤ a.Z^5 :=
  step_raise (Nat.le_trans (by decide) a.wide)
    (Nat.le_trans (Nat.le_succ _) (order_Z a)) (square_time a)

theorem route_budget (a : Band.Params) :
    journey a+1 ≤ a.Z^12*(a.H.leafTime Dense.charge+140) := by
  have hl := leaf_rate a.H Dense.charge (Nat.le_trans (by decide) a.wide) (k_succ a)
  have hu := Nat.le_trans (walk_bound a) (a.power (by decide : 5≤12))
  have hp : 0<a.Z^12 := Nat.pow_pos a.zp
  rw [journey,Nat.mul_add,Nat.mul_comm (a.Z^12) (a.H.leafTime _)]
  omega

theorem product_budget (a : Band.Params) : productTime a ≤ probeTime a := by
  apply Nat.le_trans (Nat.mul_le_mul_left _ (route_budget a))
  rw [probeTime,Product.time,Nat.mul_comm _ (_*(_+140)),Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (a.power (by decide))

theorem header_budget (a : Band.Params) : costSquare a ≤ probeTime a := by
  apply Nat.le_trans (square_time a)
  apply Nat.le_trans (a.power (by decide : 3≤697))
  exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) (leaves_pos ..))

theorem Guide.product (h : Guide e a l)
    (f : Factors (e.showing l) (fun i => (a i).H) X Y m)
    (hx : Know e x) (hy : Know e y) (hi : ∀ i, x i<(a i).H.n) (hj : ∀ i, y i<(a i).H.w) :
    RingEval e (fun i => ((a i).H.query Dense.charge (X i) (Y i) (m i) (x i) (y i)).val)
      (fun i => probeTime (a i)) := by
  apply (h.total.mono (s:=fun i => probeTime (a i)) (fun _ => header_budget _)).ringLet
  intro g hf hn
  exact ((h.pull hf).run (f.pull (h.spare.short hf)) (hx.pull hf) (hy.pull hf)
    hi hj hn).mono (fun _ => product_budget _)

end RangeMode.AG
