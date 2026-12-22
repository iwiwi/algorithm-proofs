module

public import RangeMode.AgFilterSize

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin
variable {I : Type} {e : Env I} {a : I → Band.Params}
  {j x y u v z : I → Nat} {m : I → Mem}

theorem Scalars.screenLength (h : Scalars e a) :
    Addr e (fun i => (a i).screen.length 0) :=
  (h.screenN (Know.zero e)).1.addr.mul (h.screenSize (Know.zero e)) h.room

theorem Scalars.screenCache (h : Scalars e a) :
    Addr e (fun i => (a i).screen.cache 0) := h.contexts.mul h.screenLength h.room

theorem Scalars.screenCells (h : Scalars e a) :
    Addr e (fun i => ((a i).screen.stage 0).cells) :=
  pass_cells (z:=fun i => (a i).screen.stage 0) h.room
    (h.screenSize (Know.zero e)) (h.screenSize h.room.one) (h.screenReplies (fun _ => 0))

theorem Scalars.screenPart (h : Scalars e a) :
    Addr e (fun i => (a i).screen.parts) := by
  have he := h.room
  apply (he.one.addr.add (h.screenCells.add (h.screenCache.add h.screenCache he) he) he).congr
  intro i
  change 1+(a i).screen.space 0=1+(0+(a i).screen.space 0)
  rw [Nat.zero_add]

theorem Scalars.rowSize (h : Scalars e a) :
    Addr e (fun i => (a i).screen.rowSize) :=
  h.G.capProduct (h.lit 12 (by decide)) h.room

theorem Scalars.screenDir (h : Scalars e a) :
    Addr e (fun i => (a i).screen.directory) := h.G.addr.mul h.rowSize h.room

theorem Scalars.screenWords (h : Scalars e a) :
    Addr e (fun i => (a i).screen.words) :=
  h.screenDir.add (h.screenPart.add ((h.screenSize h.room.one).mul
    (h.room.one.capSum h.w h.room) h.room) h.room) h.room

theorem Scalars.screenAddress (h : Scalars e a) (hm : Reader e m)
    (side : Bool) (hx : Know e x) (hy : Know e y) (hu : Know e u) (hv : Know e v) :
    Reader e (fun i => (a i).screen.addr 0 (m i) side (x i) (y i) (u i) (v i)) := by
  have hn := (h.code hx hy hu hv).mul h.screenLength h.room
  have hb := hm.move h.screenCells
  cases side
  · exact hb.move hn
  exact (hb.move h.screenCache).move hn

theorem Scalars.screenGet (h : Scalars e a) (hm : Reader e m)
    (hx : Know e x) (hy : Know e y) (hz : Know e z) :
    Reader e (fun i => (a i).screen.get (m i) (x i) (y i) (z i)) :=
  ((hm.move (hx.addr.mul h.rowSize h.room)).move
    (hy.capProduct (h.lit 12 (by decide)) h.room)).move (hz.capProduct h.room.three h.room)

theorem Scalars.screenLink (h : Scalars e a) (hm : Reader e m)
    (hx : Know e x) (hy : Know e y) (hz : Know e z) :
    let w := fun i => (a i).screen.wires (m i) (x i) (y i) (z i)
    Link e (fun i => (a i).screen.stage 0) (fun i => (w i).tab 0)
      (fun i => (w i).left 0) (fun i => (w i).right 0) := by
  have hg := h.screenGet hm hx hy hz
  have ht := (hm.move h.screenDir).atIndex h.room.one (Know.zero e)
  have hp := h.screenSize (Know.zero e)
  have ha := hg.nat (Know.zero e)
  have hb := hg.nat h.room.one
  have hc := (hg.view h.room.two).nat (Know.zero e)
  refine ⟨h.room,hp,h.screenSize h.room.one,h.screenReplies (fun _ => 0),
    format_blank (p:=fun i => (a i).screen.shape 1) h.room h.w
      (h.screenLow h.room.one) (h.word (fun i => descriptors _ (Nat.le_refl _))),ht,?_,?_⟩
  · exact (h.screenAddress ht false hx ha hb hc).reply h.room hp
  exact (h.screenAddress ht true hy ha hb hc).reply h.room hp

end RangeMode.AG
