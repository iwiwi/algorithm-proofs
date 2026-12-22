module

public import RangeMode.AgDenseBuild

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Probe

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {p : I → Sweep.Test} {a : I → Band.Params} {k b x y t : I → Nat} {c : I → Bool}

theorem Test.ite (h : Test e c t) (hx : Eval e x t) (hy : Eval e y t) :
    Eval e (fun i => if c i then x i else y i) t := by
  apply (((Know.zero e).eval t).choose h.bit hx hy).congr
  intro i; cases c i <;> rfl

theorem GainRow.pull (h : GainRow e a p) (hf : Refines e g f) :
    GainRow g (fun i => a (f i)) (fun i => p (f i)) :=
  ⟨h.toScalars.pull hf,fun _ => h.widthG _,h.dsize.pull hf,fun _ => h.depth _,
    h.eligible.pull hf,fun _ => h.valid _,fun hg => h.column (hf.trans hg)⟩

theorem GainRow.columns (h : GainRow e a p) : Know e (fun i => (p i).G) :=
  h.G.congr (fun i => (h.widthG i).symm)

theorem GainRow.gp (h : GainRow e a p) (i : I) : 0<(p i).G := by
  rw [h.widthG]; exact (a i).gp

theorem GainRow.breadth (h : GainRow e a p) (i : I) : (p i).G≤(a i).N := by
  rw [h.widthG]; exact GN _

theorem GainRow.contract (h : GainRow e a p) (i : I) : (p i).d*(p i).G≤(a i).N^2 := by
  rw [Nat.pow_two]
  exact Nat.mul_le_mul (Nat.le_trans (h.depth _) (dN _)) (h.breadth _)

theorem GainRow.bound (h : GainRow e a p) (i : I) : (p i).T≤(a i).N^2 :=
  Nat.le_trans (Nat.mul_le_mul_left _ (weight_length ..)) (h.contract _)

theorem GainRow.keys (h : GainRow e a p) (hk : Know e k) (hi : ∀ i, k i<(p i).d) :
    Access e (fun i => (p i).G) (fun i => gainKey (a i) (p i) (k i))
      (fun i => (a i).Z^6) := by
  constructor
  intro J g f j hf hj hl
  obtain ⟨hx,hv⟩ := h.column hf (hk.pull hf) (fun _ => hi _) hj hl
  exact hx.ite hv (((h.timesN 10 (by decide)).pull hf).eval _)

theorem GainRow.limit (h : GainRow e a p) (hi : ∀ i, k i<(p i).d)
    (i : I) (b : Nat) (hb : b<(p i).G) : gainKey (a i) (p i) (k i) b<(a i).N^5 := by
  apply Nat.lt_of_le_of_lt _ (tenN _)
  unfold gainKey
  split
  · have := bias_ok (h.valid i b _ hb (hi i)); omega
  exact Nat.le_refl _

theorem GainRow.loss (h : GainRow e a p) (hi : ∀ i, k i<(p i).d)
    (ho : Ordered e a (fun i => (p i).G) (fun i => gainKey (a i) (p i) (k i)))
    (hb : Know e b) (hl : ∀ i, b i<(p i).G) :
    Eval e (fun i => lossTo (p i) (k i) (b i)) (fun i => (a i).Z^2) := by
  have hu : Know e (fun i => gainKey (a i) (p i) (k i) (b i)) := ho.key.get (Refines.refl _) hb hl
  apply ((hu.eval _).choose ((h.timesN 10 (by decide)).eval _) (ho.upto hu) ((Know.zero _).eval _)).congr
  intro i; exact gainKey_loss (fun j hj => h.valid i j _ hj (hi i)) (hl i)

end RangeMode.AG
