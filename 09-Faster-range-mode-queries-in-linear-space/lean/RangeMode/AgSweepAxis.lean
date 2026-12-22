module

public import RangeMode.AgAxes

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Tensor Thin Digits

variable {I : Type} {e : Env I} {t n x j a : I → Nat} {L : I → List Axis} {P : Nat}
  {v : I → VectorI}

theorem Pivot.operand (h : Pivot e L P t x) (hj : Know e j)
    (hb : ∀ i, j i<span (L i) (x i)) (ha : Know e a)
    (hl : ∀ i, a i<(axis (L i) (x i)).src) :
    Eval e (fun i => AG.operand (L i) (x i) (j i) (a i)) (fun i => turn (L i) (t i)) := by
  have hu := (hj.eval _).div h.now
  have hz := ((hj.eval _).mod h.now).mod h.later
  have hq := hu.pair (ha.eval _) h.len (h.width.le (fun i =>
    Nat.le_trans (Nat.le_of_lt (outside_lt (h.good i) (h.lt i) (hb i) (hl i)))
      (src_take (h.good i) _)))
  exact hq.pair hz h.later (h.width.le (fun i =>
    Nat.le_trans (Nat.le_of_lt (operand_lt (h.good i) (h.lt i) (hb i) (hl i)))
      (span_bound (h.small i) _)))

theorem Pivot.short (h : Pivot e L P t x) (i : I) :
    (axis (L i) (x i)).dst ≤ (axis (L i) (x i)).src ∧ (axis (L i) (x i)).src≤P :=
  h.small i _ (axis_mem (h.lt i))

theorem Pivot.coefficients (h : Pivot e L P t x) (hj : Know e j) :
    Values e (fun i => (axis (L i) (x i)).src)
      (fun i => coeff (axis (L i) (x i)) (outputDigit (L i) (x i) (j i)))
      (fun i => turn (L i) (t i)) := by
  have hz : Eval e (fun i => outputDigit (L i) (x i) (j i)) (fun i => turn (L i) (t i)) :=
    ((hj.eval _).mod h.now).div h.later
  have hd := hz.switch h.list.room (P:=P) (fun i => Nat.lt_of_lt_of_le
    (output_lt (h.good i) (h.lt i) _) (Nat.le_trans (h.short i).1 (h.short i).2))
  have hc := h.op.zip hd coeff
  constructor
  intro J g f y hf hy hl
  apply ((hc.pull hf).zip (hy.switch _ (h.list.room.pull hf)
    (P:=P) (fun i => Nat.lt_of_lt_of_le (hl i) (h.short _).2)) (fun F b => F b)).int

theorem Pivot.cell (h : Pivot e L P t x) (hj : Know e j)
    (hb : ∀ i, j i<span (L i) (x i))
    (hv : Values e n (fun i => level (L i) (v i) (x i+1)) (fun i => turn (L i) (t i)))
    (hn : ∀ i, src (L i)≤n i) :
    RingEval e (fun i => level (L i) (v i) (x i) (j i)) (fun i => turn (L i) (t i)) := by
  have hm : Values e (fun i => (axis (L i) (x i)).src)
      (fun i a => level (L i) (v i) (x i+1) (AG.operand (L i) (x i) (j i) a))
      (fun i => turn (L i) (t i)) := by
    constructor
    intro J g f a hf ha hl
    apply (Values.pull hv hf).atIndex ((h.pull hf).operand (hj.pull hf) (fun _ => hb _) ha hl)
    intro i
    exact Nat.lt_of_lt_of_le (operand_lt (h.good _) (h.lt _) (hb _) (hl i))
      (Nat.le_trans (span_bound (h.small _) _) (hn _))
  exact (hm.shortDot (h.coefficients hj) h.list.room h.len (fun i => (h.short i).2)).congr
    (fun i => (level_step (h.good i) (v i) (h.lt i) (hb i)).symm)

theorem Pivot.evaluate (h : Pivot e L P t x) (hj : Know e j)
    (hv : Values e n (fun i => level (L i) (v i) (x i+1)) (fun i => turn (L i) (t i)))
    (hn : ∀ i, src (L i)≤n i) :
    RingEval e (fun i => level (L i) (v i) (x i) (j i)) (fun i => turn (L i) (t i)) := by
  apply (h.extent h.idx (fun i => Nat.le_of_lt (h.lt i))).ringLet
  intro g hf hw
  apply RingEval.splitLE hw (hj.pull hf)
  · apply ((RingKnow.zero _).eval _).congr
    intro i; exact (ite_eq_right (Nat.not_lt.mpr i.property)).symm
  have hu := hf.trans (g.on_refines (Subtype.val (p:=fun i => j i<span (L i) (x i))))
  exact (h.pull hu).cell (hj.pull hu) (fun i => i.property) (hv.pull hu) (fun _ => hn _)

end RangeMode.AG
