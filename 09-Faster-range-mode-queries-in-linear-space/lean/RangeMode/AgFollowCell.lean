module

public import RangeMode.AgCellMeaning

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Bulk Digits

theorem Cursor.Inside.small {q : Cursor} {a : Band.Params} (h : q.Inside a.H) :
    q.stride≤a.N := by
  rw [h.stride]
  exact Nat.le_trans (tileSpan_paths a (Nat.sub_le ..)) (tileSpan_small _)

variable {I : Type} {e : Env I} {a : I → Band.Params} {q : I → Cursor}
  {s o u x : I → Nat}

theorem PreparedTree.down (h : PreparedTree e a) (hreg : Snap e q)
    (hnext : ∀ i, ((q i).down (a i).H (s i) (o i) (u i)).Inside (a i).H)
    (hs : Know e s) (ho : Know e o) (hu : Addr e u) :
    SnapEval e (fun i => (q i).down (a i).H (s i) (o i) (u i)) (fun _ => 0) := by
  have hp := h.room
  have hh := (hreg.code.addr.add (hreg.stride.addr.mul hu hp) hp).know
    (h.nat (fun i => Nat.le_trans (Nat.le_of_lt (hnext i).code) (hnext i).small))
  have hk := hreg.stride.mul h.count (h.nat (fun i => (hnext i).small))
  exact SnapEval.mk (hreg.t.sub hp.one) hs ho hh hk (Know.zero _) (Know.zero _)
    (Know.zero _) (Know.zero _)

theorem PreparedTree.descend (h : PreparedTree e a) (r : Snap e q)
    (hi : ∀ i, (q i).Inside (a i).H) (hs : ∀ i, 0<(q i).s) :
    SnapEval e (fun i => (q i).follow (a i).H) (fun _ => 0) := by
  have ht i : (q i).t-1<AG.order (a i) :=
    Nat.lt_succ_of_le (Nat.le_trans (Nat.sub_le ..) (hi i).t)
  have hl i := Nat.lt_succ_of_le (hi i).s
  have hp := h.nodes (r.t.sub h.room.one) r.s ht hl
  have hx := h.nodes (r.t.sub h.room.one) (r.s.sub h.room.one) ht
    (fun i => Nat.lt_of_le_of_lt (Nat.sub_le ..) (hl i))
  have hc : Know e (fun i => (q i).cut (a i).H) :=
    h.privateCount.mul hp (h.boundN (k:=4) (by decide) (fun i => by
      rw [Nat.pow_succ' (n:=3)]
      exact Nat.mul_le_mul (private_N _) (nodes_N (ht i) _)))
  apply SnapEval.split hc r.off
  · have hf := e.on_refines (Subtype.val (p:=fun i => (q i).cut (a i).H≤(q i).off))
    have he (i : {i // (q i).cut (a i).H≤(q i).off}) :
        (q i.val).follow (a i.val).H=(q i.val).viaS (a i.val).H := by
      rw [Cursor.follow,ite_eq_right (Nat.ne_of_gt (hs _)),ite_eq_right (Nat.not_lt.mpr i.property)]
    apply SnapEval.congr (q:=fun i => (q i.val).viaS (a i.val).H) _ (fun i => (he i).symm)
    apply (h.pull hf).down (r.pull hf) _ ((r.s.sub h.room.one).pull hf)
      (((r.off.sub hc).mod hx).pull hf)
      ((h.privateCount.addr.add ((r.off.sub hc).div hx).addr h.room).pull hf)
    intro i; have hl := (hi i.val).follow; rw [he] at hl; exact hl
  have hf := e.on_refines (Subtype.val (p:=fun i => (q i).off<(q i).cut (a i).H))
  have he (i : {i // (q i).off<(q i).cut (a i).H}) :
      (q i.val).follow (a i.val).H=(q i.val).viaP (a i.val).H := by
    rw [Cursor.follow,ite_eq_right (Nat.ne_of_gt (hs _)),ite_eq_left i.property]
  apply SnapEval.congr (q:=fun i => (q i.val).viaP (a i.val).H) _ (fun i => (he i).symm)
  apply (h.pull hf).down (r.pull hf) _ (r.s.pull hf) ((r.off.mod hp).pull hf)
    ((r.off.div hp).pull hf).addr
  intro i; have hl := (hi i.val).follow; rw [he] at hl; exact hl

theorem PreparedTree.follow (h : PreparedTree e a) (r : Snap e q)
    (hi : ∀ i, (q i).Inside (a i).H) :
    SnapEval e (fun i => (q i).follow (a i).H) (fun _ => 0) := by
  apply SnapEval.split r.s (Know.zero _)
  · have hf := e.on_refines (Subtype.val (p:=fun i => (q i).s≤0))
    apply ((r.pull hf).eval _).congr
    intro i; rw [Cursor.follow,ite_eq_left (Nat.eq_zero_of_le_zero i.property)]
  have hf := e.on_refines (Subtype.val (p:=fun i => 0<(q i).s))
  exact (h.pull hf).descend (r.pull hf) (fun _ => hi _) (fun i => i.property)

theorem PreparedTree.locate (h : PreparedTree e a) (hx : Know e x)
    (hi : ∀ i, x i<(a i).H.table) :
    SnapEval e (fun i => location (a i) (x i)) (fun i => (a i).H.depth) := by
  let n := fun i => (a i).H.depth
  let q := fun i => beginCell (a i).H (x i)
  let v := fun i j => ((q i).chase (a i).H j).regs
  let g := e.iter n 9 v
  have hf := e.iter_refines n 9 v
  have hs : Snap e q := ⟨h.depth,h.shared,hx,Know.zero _,h.room.one,
    Know.zero _,Know.zero _,Know.zero _,Know.zero _⟩
  have hr : Snap g (fun p => (q p.i).chase (a p.i).H p.j) :=
    Snap.of_regs (fun _ hj => Know.acc e n 9 v hj)
  have hn := (h.pull hf).follow hr (fun p => (begin_valid (hi p.i)).path p.j)
  have hw := iterate0 (τ:=fun _ _ => 0) (v:=v)
    h.room h.depth (hs.eval (fun _ => 0)) hn
  intro j hj
  apply (hw j hj).mono
  intro i
  rw [Probe.total_const,Nat.mul_zero,Nat.add_zero]; exact Nat.le_refl _

end RangeMode.AG
