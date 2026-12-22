module

public import RangeMode.AgStripTrial

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Ladder

variable {I : Type} {e : Env I} {m tab : I → Mem} {b j w x y z : I → Nat}

theorem Know.lowBits (hx : Know e x) (hy : Know e y) :
    Know e (fun i => x i%2^y i) := by
  apply Know.withActive
  have hw : Word (e.cut (Active e)) (fun i => x i.val/2^y i.val*2^y i.val) :=
    fun i => Nat.lt_of_le_of_lt (Nat.div_mul_le_self ..) (hx.active _ i.property)
  apply ((hx.cut _).sub (((hx.shr hy).cut _).shl (hy.cut _) hw)).congr
  intro i
  have := Nat.div_add_mod' (x i.val) (2^y i.val)
  omega

theorem Know.chunk (hx : Know e x) (hw : Know e w) (hj : Know e j) :
    Know e (fun i => Packed.lane (2^w i) (x i) (j i/w i)) := by
  apply Know.withActive
  have hs : Word (e.cut (Active e)) (fun i => w i.val*(j i.val/w i.val)) := by
    intro i
    dsimp only; rw [Nat.mul_comm]
    exact Nat.lt_of_le_of_lt (Nat.div_mul_le_self ..) (hj.active _ i.property)
  have hh := (hw.cut _).mul ((hj.div hw).cut _) hs
  apply (((hx.cut _).shr hh).lowBits (hw.cut _)).congr
  intro i; rw [Packed.lane,Nat.pow_mul]

theorem Reader.groupAt (hm : Reader e m) (ht : Reader e tab) (he : Room e)
    (hg : Know e z) (hw : Know e w) (hb : Know e b) (hj : Know e j) :
    Addr e (fun i => Contour.atGroup (z i) (w i) (tab i) (m i) (b i) (j i)) := by
  have ha := (hm.view hg).nat hb
  have hx := ((hm.view hg).view hg).nat hb
  have hp := ((hm.view hg).view hg).view hg
  have hh := ((hp.view hg).atAddr ((hp.nat hb).capSum (hj.mod ha) he)).pos
  have hl := (ht.atAddr (hx.addr.pair hj.addr hw.addr he)).pos
  exact ((hm.nat hb).addr.add (hl.addr.mul (ha.addr.exp he) he) he).add
    (hh.chunk ha hj).addr he

theorem contourSize (he : Room e) (hg : Know e z) :
    Addr e (fun i => Contour.rowWords (z i)) := by
  have h := hg.addr
  exact h.add (h.add (h.add (h.add (he.two.capProduct hg he) he) he) he) he

theorem selectSize (he : Room e) (hw : Know e w) :
    Addr e (fun i => Contour.selWords (w i)) :=
  ((he.two.capProduct hw he).exp he).mul hw.addr he

structure PathStats (e : Env I) (p : I → Ladder.Path) : Prop where
  room : Room e
  q : Know e (fun i => (p i).q)
  t : Know e (fun i => (p i).t)
  h : Know e (fun i => (p i).h)
  size : Word e (fun i => (p i).q)
  height : Word e (fun i => 2^((p i).h+1))

variable {p : I → Ladder.Path}

theorem PathStats.lc (h : PathStats e p) : Addr e (fun i => (p i).lc) :=
  (selectSize h.room h.t).add ((h.h.addr.exp h.room).mul
    (contourSize h.room (h.q.div h.t)) h.room) h.room

theorem PathStats.read (h : PathStats e p) (hm : Reader e m) (hx : Know e x) (hy : Know e y) :
    Addr e (fun i => (p i).read (m i) (x i) (y i)) := by
  have hg := h.q.div h.t
  have hf := (hy.sub h.room.one).addr.mul (contourSize h.room hg) h.room
  have ha := (hm.move (selectSize h.room h.t)).move hf
  exact ha.groupAt hm h.room hg h.t (hx.div h.t) (hx.mod h.t)

end RangeMode.AG
