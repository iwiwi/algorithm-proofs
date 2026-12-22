module

public import RangeMode.AgProductBuild

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Digits Probe

def denseFields (a : Band.Params) (A : List Nat) := Dense.write a.core (a.common.P A)
def fieldCache (a : Band.Params) (A : List Nat) :=
  Fine.read (Fine.saveArray (Dense.fieldWords a.core) (denseFields a A))

def denseLeft (a : Band.Params) (A : List Nat) (c : Nat) :=
  Dense.L a.core (a.common.P A) (Dense.describe a.core (a.common.P A)) c
def denseRight (a : Band.Params) (A : List Nat) (c d : Nat) :=
  Dense.R a.core (a.common.P A) (Dense.describe a.core (a.common.P A)) c d

theorem field_valid (a : Band.Params) (A : List Nat) :
    Dense.Accurate a.core (a.common.P A) (Dense.read a.core (fieldCache a A)) :=
  Dense.read_ok (Fine.reads _ _)

theorem anchor_valid {a : Band.Params} {x : Nat} (hx : x<a.Q) : a.core.b.anchor x<a.G :=
  (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr (by change x<a.G*a.M; rw [a.GQ]; exact hx)

structure Described {I : Type} (e : Env I) (a : I → Band.Params) (A : I → List Nat) : Prop
    extends Scoring e a A where
  fieldsTape : Reader e (fun i => fieldCache (a i) (A i))

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {a : I → Band.Params} {A : I → List Nat} {x k c d : I → Nat}

theorem Described.pull (h : Described e a A) (hf : Refines e g f) :
    Described g (fun i => a (f i)) (fun i => A (f i)) :=
  ⟨h.toScoring.pull hf,h.fieldsTape.pull hf⟩

theorem Scoring.fine (h : Scoring e a A) (hx : Know e x) (hk : Know e k) :
    Know e (fun i => (a i).core.b.fine ((a i).common.P (A i)) (x i) (k i)) :=
  (h.R.sub h.room.one).min ((h.counts hk hx).sub ((h.counts hk (h.floor hx)).floorMul h.M))

theorem Described.leftMatrix (h : Described e a A) (hc : Know e c) :
    Entries e (fun i => (a i).Q) (fun i => (a i).d)
      (fun i => denseLeft (a i) (A i) (c i)) := by
  constructor
  intro J g f x y hf hx hy hl hm
  have p := h.pull hf
  have ha i := anchor_valid (hl i)
  have hd := (hc.pull hf).div p.R
  have ht := p.dense_tag p.fieldsTape (p.anchor hx) hy
  have hk := Flag.eq p.room ht (hd.div p.R)
  have hw := Flag.eq p.room (p.fine hx hy) (hd.mod p.R)
  apply Flag.int
  apply ((p.active (p.anchor hx) ha hy).and (hk.and hw)).congr
  intro i
  have hy' : y i<(a (f i)).core.b.p.D := by rw [frameD]; exact hm _
  simp only [Dense.left,flag_pair,Dense.describe,(field_valid _ _).tag _ (ha i) _ hy']
  rfl

theorem Described.rightMatrix (h : Described e a A) (hc : Know e c)
    (hi : ∀ i, c i<Dense.classes (a i).core) (hd : Know e d) :
    Entries e (fun i => (a i).Q) (fun i => (a i).d)
      (fun i => denseRight (a i) (A i) (c i) (d i)) := by
  constructor
  intro J g f x y hf hx hy hl hm
  have p := h.pull hf
  have ha i := anchor_valid (hl i)
  have ht := p.dense_rank p.fieldsTape (p.col (hc.pull hf)) (p.anchor hx) hy
  have hk := Flag.eq p.room (p.fine hx hy) ((hc.pull hf).mod p.R)
  have hw := Flag.eq p.room (ht.div p.E) (hd.pull hf)
  apply Flag.int
  apply ((p.active (p.anchor hx) ha hy).and (hk.and hw)).congr
  intro i
  have hy' : y i<(a (f i)).core.b.p.D := by rw [frameD]; exact hm _
  simp only [Dense.right,flag_pair,Dense.describe,(field_valid _ _).position _
    (Dense.col_lt (hi (f i))) _ (ha i) _ hy']
  rfl

end RangeMode.AG
