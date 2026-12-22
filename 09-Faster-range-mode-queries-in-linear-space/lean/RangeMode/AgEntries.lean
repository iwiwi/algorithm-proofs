module

public import RangeMode.AgFlags

@[expose] public section

namespace RangeMode.AG
open Thin Digits Probe Packed Deep Fringe Ladder

variable {I : Type} {e : Env I} {a : I → Band.Params} {A : I → List Nat}
  {m : I → Mem} {x k c d : I → Nat}

theorem Scalars.floor (s : Scalars e a) (hx : Know e x) :
    Know e (fun i => (a i).core.b.anchor (x i)*(a i).core.b.M) := hx.floorDiv s.M

theorem Scalars.ceil (s : Scalars e a) (hx : Know e x) (hl : ∀ i, x i<(a i).Q) :
    Know e (fun i => ((a i).core.b.anchor (x i)+1)*(a i).core.b.M) := by
  have hw : Word e (fun i => x i/(a i).M*(a i).M+(a i).M) := by
    apply s.word
    intro i
    have hM := Nat.le_trans (Nat.le_mul_of_pos_left (a i).M (a i).gp)
      (Nat.le_trans (Nat.le_of_eq (a i).GQ) (a i).QN)
    have hh := Nat.lt_of_lt_of_le (hl i) (a i).QN
    have := Nat.div_mul_le_self (x i) (a i).M
    have := headroom (a i); omega
  exact ((hx.floorDiv s.M).add s.M hw).congr (fun _ => (Nat.succ_mul ..).symm)

theorem Indexing.fine (h : Indexing e a A) (s : Scalars e a) (hx : Know e x) (hk : Know e k) :
    Know e (fun i => (a i).core.b.fine ((a i).common.P (A i)) (x i) (k i)) :=
  (s.R.sub s.room.one).min ((h.counts hk hx).sub ((h.counts hk (s.floor hx)).floorMul s.M))

theorem Indexing.live (h : Indexing e a A) (s : Scalars e a) (hx : Know e x) (hk : Know e k)
    (hl : ∀ i, x i<(a i).Q) :
    Flag e (fun i => (a i).core.b.active ((a i).common.P (A i))
      ((a i).core.b.anchor (x i)) (k i)) :=
  Flag.le s.room ((h.counts hk (s.ceil hx hl)).sub (h.counts hk (s.floor hx))) s.M

theorem flag_pair (p q : Prop) [Decidable p] [Decidable q] :
    (decide p && decide q) = decide (p ∧ q) := by
  by_cases hp : p <;> simp [hp]

theorem Indexing.left (h : Indexing e a A) (s : Scalars e a) (hm : Reader e m) (hc : Know e c) :
    Entries e (fun i => (a i).H.n) (fun i => (a i).H.d)
      (fun i => Dense.L (a i).core ((a i).common.P (A i)) (Dense.read (a i).core (m i)) (c i)) := by
  constructor
  intro J g f x y hf hx hy hl _
  have p := h.pull hf
  have r := s.pull hf
  have hl' (i) : x i < (a (f i)).Q :=
    Nat.lt_of_lt_of_eq (hl i) ((a (f i)).framed.1.trans (a (f i)).GQ)
  have hd := (hc.pull hf).div r.R
  have hk := Flag.eq r.room (r.dense_tag (hm.pull hf) (r.anchor hx) hy) (hd.div r.R)
  have hw := Flag.eq r.room (p.fine r hx hy) (hd.mod r.R)
  apply Flag.int
  apply ((p.live r hx hy hl').and (hk.and hw)).congr
  intro i; simp only [Dense.left,flag_pair]

theorem Indexing.right (h : Indexing e a A) (s : Scalars e a) (hm : Reader e m)
    (hc : Know e c) (hd : Know e d) :
    Entries e (fun i => (a i).H.w) (fun i => (a i).H.d)
      (fun i => Dense.R (a i).core ((a i).common.P (A i)) (Dense.read (a i).core (m i))
        (c i) (d i)) := by
  constructor
  intro J g f x y hf hx hy hl _
  have p := h.pull hf
  have r := s.pull hf
  have hl' (i) : x i < (a (f i)).Q :=
    Nat.lt_of_lt_of_eq (hl i) ((a (f i)).framed.2.1.trans (a (f i)).GQ)
  have ht := r.dense_rank (hm.pull hf) (r.col (hc.pull hf)) (r.anchor hx) hy
  have hk := Flag.eq r.room (p.fine r hx hy) ((hc.pull hf).mod r.R)
  have hw := Flag.eq r.room (ht.div r.E) (hd.pull hf)
  apply Flag.int
  apply ((p.live r hx hy hl').and (hk.and hw)).congr
  intro i; simp only [Dense.right,flag_pair]; rfl

end RangeMode.AG
