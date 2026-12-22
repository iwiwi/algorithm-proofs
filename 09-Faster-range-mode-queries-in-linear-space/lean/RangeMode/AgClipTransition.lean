module

public import RangeMode.AgClipTake

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe Meet Thin

variable {I : Type} {e : Env I} {a : I → Band.Params} {p : I → Clip.Tile}
  {l : I → Items} {j k s x n b c z : I → Nat}

theorem LocalClip.transition (h : LocalClip e a p s) (v : ItemData e a l)
    (hj : Know e j) (hu : ∀ i, j i<(a i).Z^18)
    (hb : Know e b) (hw : ∀ i, b i<(p i).box.p.size)
    (hc : Know e c) (hi : ∀ i, c i<(p i).box.codes)
    (hk : Know e k) (hl : ∀ i, k i<(p i).box.one) :
    Writes e (fun _ => 1)
      (fun i _ => (((p i).map (l i) (s i)).transition (j i) (b i) (c i)).record (k i))
      (fun i => (a i).Z^13) (fun i => 8*(a i).Z) := by
  have hm := h.mix (z:=fun _ => 0) v hj hu hb hw hc hi
  have hh i := mixed_bound (p i) (l i) (s i) (j i) (c i) (hw i)
  have ht i := h.before.tZ i
  simp only [Nat.pow_one] at ht
  have hy i := Nat.le_trans (hh i) (Nat.add_le_add (h.nZ i) (ht i))
  refine Writes.usingTable hm (b:=fun _ => 0) ?_ ?_ ?_ (fun _ => Zpower_pos ..) ?_
  · intro i; have := hy i; dsimp only; omega
  · intro i; have := hy i; have := (a i).wide; dsimp only; omega
  · intro i
    have := hy i
    apply Nat.le_trans _ ((a i).power (show 2≤13 by decide))
    apply Nat.le_trans _ (factorZ _ (oneZ _)); dsimp only; omega
  intro J g f hf hx
  have hz := (h.before.pull hf).accCell hx.list (fun _ => hh _) (hk.pull hf) (fun _ => hl _)
  refine (Writes.single (h.room.pull hf) (hz.raiseZ (by decide))).congr ?_
  exact fun i _ _ => acc_cell _ _

theorem LocalClip.codes (h : LocalClip e a p s) :
    Know e (fun i => (p i).box.codes) := by
  apply h.spec.codes.know
  apply h.nat
  intro i
  have ht := (p i).roomH
  rw [h.zeq] at ht
  exact Nat.le_trans ht (powerN _ (by decide))

theorem LocalClip.one (h : LocalClip e a p s) :
    Know e (fun i => (p i).box.one) := by
  apply h.spec.one.know
  apply h.broad
  intro i
  have := h.before.small i; have := NN (a i)
  unfold Clip.Panel.one; omega

theorem LocalClip.widthCodes (h : LocalClip e a p s) :
    Know e (fun i => (p i).box.widthCodes) :=
  h.spec.part.know (h.square (fun i => by
    have hx := (p i).roomH; rw [h.zeq] at hx
    have hy : (p i).box.one≤(a i).Z^2 := by
      have := h.nZ i
      apply Nat.le_trans _ (factorZ _ (oneZ _))
      unfold Clip.Panel.one; have := twoZ (a i); omega
    rw [Nat.pow_two]
    exact Nat.mul_le_mul (Nat.le_trans hx (powerN _ (by decide)))
      (Nat.le_trans hy (powerN _ (by decide)))))

theorem LocalClip.widthRow (h : LocalClip e a p s) :
    Know e (fun i => (p i).box.widthRow) := by
  apply h.spec.line.know
  apply h.nat
  intro i
  have hx := (p i).size
  rw [h.zeq] at hx
  have hy : 0<(p i).box.n := Nat.pow_pos (by decide)
  exact Nat.le_trans (Nat.le_mul_of_pos_left _ hy) (Nat.le_trans (Nat.le_add_left ..)
    (Nat.le_trans hx (powerN _ (by decide))))

end RangeMode.AG
