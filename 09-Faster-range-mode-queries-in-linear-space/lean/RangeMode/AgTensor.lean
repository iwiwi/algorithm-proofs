module

public import RangeMode.AgGrid

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Tensor Thin Digits

def stack (w V : Nat) (L : List Axis) (x : VectorI) :=
  grid V (fun r j => residue w (level L x (L.length-r) j))

def stackSize (V : Nat) (L : List Axis) := (L.length+1)*V

def stackTime (V : Nat) (L : List Axis) (t : Nat) :=
  steps (L.length+1) (steps V (turn L t))

variable {I : Type} {e : Env I} {t n x j d r V l : I → Nat}
  {L : I → List Axis} {P : Nat} {v : I → VectorI}

theorem Axes.pad (h : Axes e L P t) (hj : Know e j)
    (hv : Values e (fun i => src (L i)) v (fun i => turn (L i) (t i))) :
    RingEval e (fun i => level (L i) (v i) (L i).length (j i))
      (fun i => turn (L i) (t i)) := by
  apply h.size.ringLet
  intro g hf hw
  apply RingEval.splitLE hw (hj.pull hf)
  · apply ((RingKnow.zero _).eval _).congr
    intro i; rw [level_end]; exact (ite_eq_right (Nat.not_lt.mpr i.property)).symm
  let u := (Subtype.val (p:=fun i => j i<src (L i)))
  apply (hv.get (hf.trans (g.on_refines u)) ((hj.pull hf).cut _) (fun i => i.property)).congr
  intro i
  rw [level_end,ite_eq_left i.property]
  rfl

theorem Axes.previous (h : Axes e L P t) (hr : Know e r) (hV : Know e V)
    (hp : ∀ i, 0<r i) (hl : ∀ i, r i≤(L i).length) (hn : ∀ i, src (L i)≤V i)
    (hb : Buffer e d (fun i => r i*V i) (fun i => stack (e.a i).w (V i) (L i) (v i))) :
    Values e V (fun i => level (L i) (v i) ((L i).length-r i+1)) (fun i => turn (L i) (t i)) := by
  have hw := (Buffer.part (n:=r) (v:=fun i a b => residue (e.a i).w
    (level (L i) (v i) ((L i).length-a) b)) hb (hr.sub h.list.room.one) hV
      (fun i => Nat.sub_lt (hp i) Nat.zero_lt_one)
      (fun i => Nat.lt_of_lt_of_le (good_sizes (h.good i)).1 (hn i)))
  apply Buffer.int (hw.congr _)
  intro i
  rw [show (L i).length-(r i-1)=(L i).length-r i+1 by have := hp i; have := hl i; omega]
  rfl

theorem Axes.rowCell (h : Axes e L P t) (hr : Know e r) (hj : Know e j) (hV : Know e V)
    (hl : ∀ i, r i≤(L i).length) (hn : ∀ i, src (L i)≤V i)
    (hv : Values e (fun i => src (L i)) v (fun i => turn (L i) (t i)))
    (hb : Buffer e d (fun i => r i*V i) (fun i => stack (e.a i).w (V i) (L i) (v i))) :
    RingEval e (fun i => level (L i) (v i) ((L i).length-r i) (j i))
      (fun i => turn (L i) (t i)) := by
  apply RingEval.splitLE hr (Know.zero _)
  · have hf := e.on_refines (Subtype.val (p:=fun i => r i≤0))
    apply ((h.pull hf).pad (hj.pull hf) (hv.pull hf)).congr
    intro i; rw [Nat.eq_zero_of_le_zero i.property,Nat.sub_zero]
  have hf := e.on_refines (Subtype.val (p:=fun i => 0<r i))
  have ha := h.pull hf
  have prev := ha.previous (hr.pull hf) (hV.pull hf) (fun i => i.property)
    (fun i => hl i.val) (fun i => hn i.val) (hb.pull hf)
  have ht := Pivot.mk ha (ha.list.length.sub (hr.pull hf))
    (fun i => Nat.sub_lt (Nat.lt_of_lt_of_le i.property (hl i.val)) i.property)
  exact ht.evaluate (hj.pull hf) prev (fun i => hn i.val)

theorem Region.tensor (b : Region e l d (fun i => stackSize (V i) (L i)))
    (h : Axes (e.showing l) L P t) (hV : Know (e.showing l) V)
    (hw : Word e (fun i => (L i).length+1)) (hn : ∀ i, src (L i)≤V i)
    (hv : Values (e.showing l) (fun i => src (L i)) v (fun i => turn (L i) (t i))) :
    Act e (fill e d (fun i => stackSize (V i) (L i))
      (fun i => stack (e.a i).w (V i) (L i) (v i)))
      (fun i => stackTime (V i) (L i) (t i)) := by
  apply b.grid (n:=fun i => (L i).length+1)
    (v:=fun i a b => residue (e.a i).w (level (L i) (v i) ((L i).length-a) b))
    (t:=fun i => steps (V i) (turn (L i) (t i)))
    (h.list.length.add h.list.room.one hw) hV
    (fun i => Nat.lt_of_lt_of_le (good_sizes (h.good i)).1 (hn i))
  intro J g f r hf hr hl hb hg
  let G := g.showing (first d V f r)
  have hu : Buffer G (d ∘ f) (fun i => r i*V (f i))
      (fun i => stack (G.a i).w (V (f i)) (L (f i)) (v (f i))) := by
    apply hb.congr
    intro i
    rw [show G.a i=e.a (f i) from hf.same i]
    rfl
  have hv' : Values G (V ∘ f)
      (fun i => level (L (f i)) (v (f i)) ((L (f i)).length-r i))
      (fun i => turn (L (f i)) (t (f i))) := by
    constructor
    intro K u w j hh hj _
    have hw' := hf.trans hh
    exact (h.pull hw').rowCell (hr.pull hh) hj (hV.pull hw')
      (fun i => Nat.le_of_lt_succ (hl (w i))) (fun i => hn _) (hv.pull hw')
      ((hu.pull hh).congr (fun i => by rw [hh.same]))
  apply (hg.eval hv').congr
  intro i
  unfold fill encode
  rw [show g.a i=e.a (f i) from hf.same i]
  exact EqTo.refl _ _

theorem Buffer.tensor (hb : Buffer e d (fun i => stackSize (V i) (L i))
    (fun i => stack (e.a i).w (V i) (L i) (v i))) (h : Axes e L P t)
    (hV : Know e V) (hn : ∀ i, src (L i)≤V i) :
    Values e (fun i => dst (L i)) (fun i => Tensor.run ((L i).map Tensor.dense) (v i))
      (fun _ => 0) := by
  have hv := (Buffer.part (n:=fun i => (L i).length+1) (v:=fun i a b => residue (e.a i).w
    (level (L i) (v i) ((L i).length-a) b)) hb h.list.length hV
      (fun _ => Nat.lt_succ_self _)
      (fun i => Nat.lt_of_lt_of_le (good_sizes (h.good i)).1 (hn i)))
  constructor
  intro J g f j hf hj hl
  apply Eval.congr ((hv.pull hf).get hj (fun i => Nat.lt_of_lt_of_le (hl i)
    (Nat.le_trans (narrow_out (h.small _)) (hn _))))
  intro i
  dsimp only
  rw [Nat.sub_self,level_start _ _ (hl i),hf.same]

theorem stack_le (n : Nat) (L : List Axis) (t : Nat) : stackSize n L ≤ stackTime n L t :=
  Nat.mul_le_mul_left _ (Nat.le_trans (steps_ge _ _) (Nat.le_succ _))

end RangeMode.AG
