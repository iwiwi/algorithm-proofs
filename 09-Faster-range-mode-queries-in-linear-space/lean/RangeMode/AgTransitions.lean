module

public import RangeMode.AgFocus

@[expose] public section

namespace RangeMode.AG
open Thin Bulk Rule

variable {I : Type} {e : Env I} {a : I → Band.Params} {q : I → Cursor} {l u v : I → Nat}

theorem Focus.own (h : Focus e a l q) (ht : ∀ i, 0<(q i).t) (hs : ∀ i, 0<(q i).s)
    (hr : ∀ i, (q i).rank<(q i).pCount) :
    SnapEval e (fun i => (q i).ownChild (a i).H) (fun i => costSquare (a i)) := by
  have s := h.guide.clock
  have ok (i) := (h.legal i).own (ht i) (hs i) (hr i)
  have p := s.own h.regs.i h.regs.j
  have hc := (h.regs.code.addr.add (h.regs.stride.capProduct p s.room) s.room).know
    (s.nat (fun i => (ok i).codeWord))
  have hw : Word e (fun i => (q i).off+Rule.own (a i).H.m (q i).i (q i).j*(q i).pWidth (a i).H) :=
    s.word (fun i => (ok i).offWord)
  have hd := (h.regs.off.eval _).add ((p.eval _).mul h.pWidth (hw.le (fun _ => Nat.le_add_left ..))) hw
  exact SnapEval.mk (h.down.eval _) (h.regs.s.eval _) hd (hc.eval _) ((h.stride ht).eval _)
    ((h.regs.i.div s.rowSize).eval _) ((h.regs.j.div s.colSize).eval _)
    ((Know.toggle (b:=fun i => (q i).neg) h.regs.neg s.room).eval _) (h.regs.rank.eval _)

theorem Focus.shared (h : Focus e a l q) (ht : ∀ i, 0<(q i).t) (hs : ∀ i, 0<(q i).s)
    (hu : Know e u) (hv : Know e v) (ha : ∀ i, u i<2) (hb : ∀ i, v i<3) :
    SnapEval e (fun i => (q i).sharedChild (a i).H (u i) (v i)) (fun i => costSquare (a i)) := by
  have s := h.guide.clock
  have ok (i) := (h.legal i).shared (ht i) (hs i) (ha i) (hb i)
  have p := s.branch h.regs.i h.regs.j hu hv ha hb
  have cl := s.privateCount.capSum p s.room
  have hc := (h.regs.code.addr.add (h.regs.stride.addr.mul cl s.room) s.room).know
    (s.nat (fun i => (ok i).codeWord))
  have hw : Word e (fun i => (q i).off+privateCount (a i).H.m*(q i).pWidth (a i).H +
      Rule.shared (a i).H.m (q i).i (q i).j (u i) (v i)*(q i).sWidth (a i).H) :=
    s.word (fun i => (ok i).offWord)
  have w₁ := hw.le (y:=fun i => (q i).off+privateCount (a i).H.m*(q i).pWidth (a i).H)
    (fun _ => Nat.le_add_right ..)
  have h₁ := (s.privateCount.eval _).mul h.pWidth (w₁.le (fun _ => Nat.le_add_left ..))
  have h₂ := (p.eval _).mul h.sWidth (hw.le (fun _ => Nat.le_add_left ..))
  have hd := ((h.regs.off.eval _).add h₁ w₁).add h₂ hw
  have hr := ((h.regs.rank.eval _).sub h.pCount).mod h.sCount
  exact SnapEval.mk (h.down.eval _) (h.reduce.eval _) hd (hc.eval _) ((h.stride ht).eval _)
    ((h.regs.i.div s.rowSize).eval _) ((h.regs.j.div s.colSize).eval _)
    (h.regs.neg.eval _) hr

theorem Focus.arm (h : Focus e a l q) (ht : ∀ i, 0<(q i).t) (hs : ∀ i, 0<(q i).s) :
    SnapEval e (fun i => (q i).sharedChild (a i).H ((q i).arm/3) ((q i).arm%3))
      (fun i => costSquare (a i)) := by
  have hu : Eval e (fun i => (q i).arm) (fun i => costSquare (a i)) :=
    ((h.regs.rank.eval _).sub h.pCount).div h.sCount
  apply SnapEval.letVal hu
  intro g hf hx
  have h3 := (h.guide.clock.room.pull hf).three
  exact (h.pull hf).shared ht hs (hx.div h3) (hx.mod h3)
    (fun i => Cursor.arm_lt ((h.legal i).arm (ht i) (hs i))) (fun _ => Nat.mod_lt _ (by decide))

theorem Focus.fork (h : Focus e a l q) (ht : ∀ i, 0<(q i).t) (hs : ∀ i, 0<(q i).s) :
    SnapEval e (fun i => (q i).advance (a i).H) (fun i => costSquare (a i)) := by
  apply SnapEval.letVal h.pCount
  intro g hf hp
  have hh : Focus g a l q := h.pull hf
  apply SnapEval.split hp hh.regs.rank
  · have hu := g.on_refines (Subtype.val (p:=fun i => (q i).pCount≤(q i).rank))
    apply ((hh.pull hu).arm (fun _ => ht _) (fun _ => hs _)).congr
    intro i
    rw [Cursor.advance,ite_eq_right (Nat.ne_of_gt (ht _)),ite_eq_right (Nat.ne_of_gt (hs _)),
      ite_eq_right (Nat.not_lt.mpr i.property)]; rfl
  have hu := g.on_refines (Subtype.val (p:=fun i => (q i).rank<(q i).pCount))
  apply ((hh.pull hu).own (fun _ => ht _) (fun _ => hs _) (fun i => i.property)).congr
  intro i
  rw [Cursor.advance,ite_eq_right (Nat.ne_of_gt (ht _)),ite_eq_right (Nat.ne_of_gt (hs _)),
    ite_eq_left i.property]

theorem Focus.advance (h : Focus e a l q) :
    SnapEval e (fun i => (q i).advance (a i).H) (fun i => costSquare (a i)) := by
  apply SnapEval.split h.regs.t (Know.zero _)
  · have hf := e.on_refines (Subtype.val (p:=fun i => (q i).t≤0))
    apply ((h.regs.pull hf).eval _).congr
    intro i
    rw [Cursor.advance,ite_eq_left (Nat.eq_zero_of_le_zero i.property)]
  have hf := e.on_refines (Subtype.val (p:=fun i => 0<(q i).t))
  apply SnapEval.split (h.regs.s.pull hf) (Know.zero _)
  · have hu := (e.cut (fun i => 0<(q i).t)).on_refines (Subtype.val (p:=fun i => (q i.val).s≤0))
    apply ((h.regs.pull (hf.trans hu)).eval _).congr
    intro i
    rw [Cursor.advance,ite_eq_right (Nat.ne_of_gt i.val.property),ite_eq_left (Nat.eq_zero_of_le_zero i.property)]
  have hu := (e.cut (fun i => 0<(q i).t)).on_refines (Subtype.val (p:=fun i => 0<(q i.val).s))
  exact (h.pull (hf.trans hu)).fork (fun i => i.val.property) (fun i => i.property)

def walkCost (a : Band.Params) := steps a.H.depth (costSquare a)

theorem Focus.walk (h : Focus e a l q) :
    SnapEval e (fun i => (q i).walk (a i).H (a i).H.depth) (fun i => walkCost (a i)) := by
  let n := fun i => (a i).H.depth
  let v := fun i j => ((q i).walk (a i).H j).regs
  let g := e.iter n 9 v
  have hf := e.iter_refines n 9 v
  have hh : Focus g (fun p => a p.i) (fun p => l p.i)
      (fun p => (q p.i).walk (a p.i).H p.j) :=
    ⟨h.guide.pull hf,Snap.of_regs (fun _ hj => Know.acc e n 9 v hj),
      fun p => (h.legal p.i).walk p.j⟩
  have hw := iterate0 (τ:=fun i _ => costSquare (a i)) (v:=v)
    h.guide.clock.room h.guide.clock.depth (h.regs.eval (fun _ => 0)) hh.advance
  intro j hj
  apply (hw j hj).mono
  intro i
  rw [Probe.total_const,walkCost,steps,Nat.mul_succ]; omega

end RangeMode.AG
