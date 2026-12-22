module

public import RangeMode.AgQueryContext

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Probe Packed Deep Fringe Ladder Sweep
variable {I : Type} {e : Env I} {a : I → Band.Params} {A : I → List Nat}
  {l u v z : I → Nat} {m : I → Mem}

theorem Scalars.gridRoom (h : Scalars e a) :
    Addr e (fun i => (a i).grid.room) := h.screenDir

theorem Scalars.patchLine (h : Scalars e a) :
    Addr e (fun i => (a i).grid.line) := h.G.capProduct h.screenLists h.room

theorem Scalars.delay (h : Scalars e a) :
    Addr e (fun i => (a i).screen.delay) := (h.lit 8 (by decide)).capProduct h.r h.room

theorem Scalars.patchSize (h : Scalars e a) :
    Addr e (fun i => (a i).grid.patchSize) :=
  (h.G.capProduct h.G h.room).add (h.delay.mul h.patchLine h.room) h.room

theorem Scalars.locate (h : Scalars e a) (hm : Reader e m) (hu : Know e u) (hv : Know e v) :
    Reader e (fun i => (a i).grid.locate (m i) (u i) (v i)) := by
  have hl := (hm.move (hu.capProduct h.G h.room)).nat hv
  exact ((hm.move (h.G.capProduct h.G h.room)).move (hl.addr.mul h.patchLine h.room)).move
    (hu.capProduct h.screenLists h.room)

theorem QueryContext.entries (h : QueryContext e a A l) :
    Addr (e.showing l) (fun i => (a i).grid.entries) :=
  (h.scalars.delay.mul h.types.addr h.scalars.room).mul h.scalars.contexts h.scalars.room

theorem QueryContext.volume (h : QueryContext e a A l) :
    Addr (e.showing l) (fun i => (a i).grid.volume) :=
  h.entries.mul h.scalars.bins.size h.scalars.room

theorem QueryContext.gridWords (h : QueryContext e a A l) :
    Addr (e.showing l) (fun i => (a i).grid.words) :=
  h.scalars.gridRoom.add (h.volume.add h.volume h.scalars.room) h.scalars.room

theorem QueryContext.fixed (h : QueryContext e a A l) :
    Addr (e.showing l) (fun i => (a i).grid.fixed) := by
  have hs := h.scalars
  exact hs.screenWords.add (h.gridWords.add (hs.patchSize.add hs.patchSize hs.room)
    hs.room) hs.room

def ticketAt (a : Band.Params) (m : Mem) (u v z : Nat) :=
  view (view (view m (u*(a.grid.G*(4*3)))) (v*(4*3))) (z*3)

theorem Scalars.ticket (h : Scalars e a) (hm : Reader e m)
    (hu : Know e u) (hv : Know e v) (hz : Know e z) :
    Reader e (fun i => ticketAt (a i) (m i) (u i) (v i) (z i)) :=
  h.screenGet hm hu hv hz

def deskLeft (a : Band.Params) (m : Mem) (u v z : Nat) :=
  view (view m a.grid.room) ((ticketAt a m u v z 0).toNat*a.bins.size)

def deskRight (a : Band.Params) (m : Mem) (u v z : Nat) :=
  view (view (view m a.grid.room) a.grid.volume) ((ticketAt a m u v z 1).toNat*a.bins.size)

def deskSeed (a : Band.Params) (m : Mem) (u v z : Nat) :=
  (ticketAt a m u v z 2).toNat

theorem QueryContext.tickets (h : QueryContext e a A l) (hm : Reader (e.showing l) m)
    (hu : Know (e.showing l) u) (hv : Know (e.showing l) v) (hz : Know (e.showing l) z) :
    Reader (e.showing l) (fun i => deskLeft (a i) (m i) (u i) (v i) (z i)) ∧
    Reader (e.showing l) (fun i => deskRight (a i) (m i) (u i) (v i) (z i)) ∧
    Know (e.showing l) (fun i => deskSeed (a i) (m i) (u i) (v i) (z i)) := by
  have hs := h.scalars
  have ht := hs.ticket hm hu hv hz
  have hb := hm.move hs.gridRoom
  exact ⟨hb.move ((ht.nat (Know.zero _)).addr.mul hs.bins.size hs.room),
    (hb.move h.volume).move ((ht.nat hs.room.one).addr.mul hs.bins.size hs.room),
    ht.nat hs.room.two⟩

end RangeMode.AG
