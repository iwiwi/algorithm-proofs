module

public import RangeMode.AgBucketRead

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe

variable {I : Type} {e : Env I} {a : I → Band.Params} {A : I → List Nat}
  {z : ∀ i, Geometry (a i)} {r : Bool} {l x k c j : I → Nat} {b : I → Bool}

theorem implication_bit (x y u v : Nat) :
    ((!decide (x<y)) || decide (u≤v)) = decide (x<y → u≤v) := by
  by_cases h : x<y <;> simp [h]

theorem IndexedSide.accepts (h : IndexedSide e a A z r)
    (hl : Know e l) (hi : ∀ i, l i<(a i).screen.delay)
    (hx : Know e x) (hx' : ∀ i, x i<(a i).G) (hc : Know e c)
    (hj : Know e j) (hj' : ∀ i, j i<(a i).w)
    (hk : Know e k) (hk' : ∀ i, k i<(z i).grid.D) :
    Test e (fun i => ((z i).grid.z r).accepts ((a i).common.P (A i)) (l i) (x i) (c i) (j i) (k i))
      (fun i => (a i).Z) := by
  apply (h.laneAt hc hj hj').letVal
  intro g hf hv
  have p := h.pull hf
  have ht := hv.div p.wSq
  have hu := hv.mod p.wSq
  have hp := p.bin (hl.pull hf) hi (hj.pull hf) hj' ht (fun _ => lane_slot ..)
    (hx.pull hf) hx' (hk.pull hf) hk'
  exact ((((Flag.lt p.room ht p.cap).neg p.room).or (Flag.le p.room hp hu)).congr
    (fun _ => implication_bit ..)).atTime _

theorem IndexedSide.validLookup (h : IndexedSide e a A z r)
    (hl : Know e l) (hi : ∀ i, l i<(a i).screen.delay)
    (hx : Know e x) (hx' : ∀ i, x i<(a i).G) (hc : Know e c)
    (hk : Know e k) (hk' : ∀ i, k i<(z i).grid.D) :
    Test e (fun i => ((z i).grid.z r).lookup ((a i).common.P (A i)) (l i) (x i) (c i) (k i))
      (fun i => (a i).Z^3) := by
  refine ((Test.every (t:=fun i => (a i).Z)
    (b:=fun i j => ((z i).grid.z r).accepts ((a i).common.P (A i)) (l i) (x i) (c i) j (k i))
    h.room h.w ?_).congr ?_).mono ?_
  · intro J g f j hf hj hj'
    exact (h.pull hf).accepts (hl.pull hf) (fun _ => hi _) (hx.pull hf)
      (fun _ => hx' _) (hc.pull hf) hj hj' (hk.pull hf) (fun _ => hk' _)
  · intro i
    have hu : k i<((z i).grid.z r).d := hk' i
    rw [Sweep.Zone.lookup,decide_eq_true hu,Bool.true_and]; rfl
  exact fun _ => step_by _ (Nat.le_trans (w_Z _) (Nat.le_of_eq (Nat.pow_one _).symm))
    (Nat.le_of_eq (Nat.pow_one _).symm)

theorem IndexedSide.lookup (h : IndexedSide e a A z r)
    (hl : Know e l) (hi : ∀ i, l i<(a i).screen.delay)
    (hx : Know e x) (hx' : ∀ i, x i<(a i).G) (hc : Know e c) (hk : Know e k) :
    Test e (fun i => ((z i).grid.z r).lookup ((a i).common.P (A i)) (l i) (x i) (c i) (k i))
      (fun i => (a i).Z^3) := by
  apply Eval.casesLE h.D hk
  · apply ((Know.zero _).eval _).congr
    intro i
    have hu : ¬k i.val<((z i.val).grid.z r).d := Nat.not_lt_of_ge i.property
    simp only [Sweep.Zone.lookup,decide_eq_false hu,Bool.false_and]; rfl
  have hf := e.on_refines (Subtype.val (p:=fun i => k i<(z i).grid.D))
  exact (h.pull hf).validLookup (hl.pull hf) (fun _ => hi _) (hx.pull hf) (fun _ => hx' _)
    (hc.pull hf) (hk.pull hf) (fun i => i.property)

end RangeMode.AG
