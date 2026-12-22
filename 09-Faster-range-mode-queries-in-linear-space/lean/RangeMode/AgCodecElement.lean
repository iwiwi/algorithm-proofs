module

public import RangeMode.AgRimLists

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Sift (Format)
open Thin Probe Contour Unary

variable {I : Type} {e : Env I} {a : I → Band.Params} {p : I → Format}
  {x j c : I → Nat}

theorem Codec.select (h : Codec e a p) (hx : Know e x) (hj : Know e j)
    (hi : ∀ i, j i<(p i).a) :
    Eval e (fun i => selectVal (p i).t (x i) (j i)) (fun i => (a i).Z^3) := by
  have hw := h.logWord h.twice
  have hp : Access e (fun i => 2*(p i).t) (fun i k => bit (decide ((pop k (x i)).val≤j i)))
      (fun i => 2*(p i).t) := by
    constructor
    intro J g f k hf hk hl
    have hu := KnownPop (h.room.pull hf) hk ((hw.pull hf).le
      (fun i => Nat.le_of_lt (hl i))) (hx.pull hf)
    apply (hu.mono (fun i => Nat.le_of_lt (hl i))).letVal
    intro l hl' ha
    exact Know.eval (Flag.le (h.room.pull (hf.trans hl')) ha (hj.pull (hf.trans hl'))) _
  have hb := hj.add h.room.one (hw.le (fun i => by have := hi i; have := (p i).slots; omega))
  apply ((hp.sum h.room h.doubled _).sub (hb.eval _)).mono
  · intro i
    exact Nat.le_trans (steps_le (Nat.mul_le_mul_left _ (h.fit i))
      (Nat.mul_le_mul_left _ (h.fit i))) (bitCost _)
  apply hw.le
  intro i
  exact Nat.le_trans (total_bound (a:=1) (fun _ _ => bit_le _)) (Nat.le_of_eq (Nat.mul_one _))

theorem Codec.len (h : Codec e a p) (hc : Know e c) :
    Know e (fun i => (p i).len (c i)) := (hc.div h.low).div h.masks

theorem Codec.tZ (h : Codec e a p) (i : I) : (p i).a≤(a i).Z^1 := by
  rw [Nat.pow_one]
  exact Nat.le_trans (p i).slots (Nat.le_trans (h.fit i) (a i).tiny)

theorem Codec.elem (h : Codec e a p) (hc : Know e c) (hj : Know e j) (hi : ∀ i, j i<(p i).a) :
    Eval e (fun i => (p i).elem (c i) (j i)) (fun i => (a i).Z^3) := by
  have hw : Word e (fun i => (p i).elem (c i) (j i)) :=
    h.broad (fun i => Nat.le_trans (Nat.le_of_lt (elem_le ..))
      (Nat.mul_le_mul (by decide : 3≤8192) (h.small i)))
  have hs := h.select ((hc.div h.low).mod h.masks) hj hi
  have hn := ((hc.mod h.low).digitQuot h.base hj h.room).mono
    (s:=fun i => (a i).Z^3) (fun i => Nat.le_trans (Nat.le_of_lt (hi i))
      (Nat.le_trans (h.tZ i) ((a i).power (by decide))))
  exact (hs.mul (h.base.eval _) (hw.le (fun _ => Nat.le_add_right ..))).add
    (hn.mod (h.base.eval _)) hw

theorem Codec.reading (h : Codec e a p) (hc : Know e c) (hi : ∀ i, c i<(p i).size) :
    Access e (fun i => ((p i).read (c i)).length)
      (fun i => nth ((p i).read (c i))) (fun i => (a i).Z^3) := by
  constructor
  intro J g f j hf hj hl
  have hh i := hl i
  simp only [Format.read_len] at hh
  apply ((h.pull hf).elem (hc.pull hf) hj
    (fun i => Nat.lt_of_lt_of_le (hh i) (Format.len_le (hi _)))).congr
  intro i; exact (nth_map_range (hh i) _).symm

theorem Codec.readLength (h : Codec e a p) (hc : Know e c) :
    Know e (fun i => ((p i).read (c i)).length) :=
  (h.len hc).congr (fun _ => (Format.read_len ..).symm)

end RangeMode.AG
