module

public import RangeMode.AgMeetQuery

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin
variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {p : I → Meet.Atlas} {j k s n l : I → Nat}
  {a b : I → Mem} {v : I → Tape} {x y : I → Meet.Items}

structure AtlasStats (e : Env I) (p : I → Meet.Atlas) : Prop where
  room : Room e
  r : Know e (fun i => (p i).r)
  small : Word e (fun i => (p i).Z^64)

theorem AtlasStats.pull (h : AtlasStats e p) (hf : Refines e g f) :
    AtlasStats g (fun i => p (f i)) :=
  ⟨h.room.pull hf,h.r.pull hf,h.small.pull hf⟩

theorem AtlasStats.five (h : AtlasStats e p) : Know e (fun i => 5*(p i).r) := by
  apply ((Addr.literal h.room 5).mul h.r.addr h.room).know
  apply h.small.le
  intro i
  let q := (p i).index 0
  have := q.tall; have := q.small
  change 5*q.r≤q.Z^64
  have hh : q.Z ≤ q.Z^64 := by simpa using q.bigger (by decide : 1≤64)
  omega

theorem AtlasStats.index (h : AtlasStats e p) (hj : Know e j) :
    MeetStats e (fun i => (p i).index (j i)) :=
  ⟨h.room,h.r,h.five.min (h.r.max hj),h.small⟩

theorem AtlasStats.Z (h : AtlasStats e p) :
    Know e (fun i => (p i).Z) := (h.index (Know.zero e)).Z

theorem AtlasStats.t (h : AtlasStats e p) :
    Know e (fun i => (p i).t) := (h.index (Know.zero e)).t

theorem AtlasStats.row (h : AtlasStats e p) :
    Addr e (fun i => (p i).row) := h.Z.addr.powNat h.room 17

theorem AtlasStats.seeds (h : AtlasStats e p) :
    Addr e (fun i => (p i).seeds) := h.Z.addr.powNat h.room 6

theorem AtlasStats.stride (h : AtlasStats e p) :
    Addr e (fun i => (p i).stride) := h.seeds.mul h.row h.room

theorem AtlasStats.rad (h : AtlasStats e p) :
    Addr e (fun i => 5*(p i).r+1) := h.five.capSum h.room.one h.room

theorem AtlasStats.words (h : AtlasStats e p) :
    Addr e (fun i => (p i).words) :=
  h.room.one.addr.add (h.rad.mul h.stride h.room) h.room

theorem AtlasStats.atSeed (h : AtlasStats e p) (ha : Reader e a)
    (hj : Know e j) (hs : Know e s) :
    Reader e (fun i => (p i).atSeed (a i) (j i) (s i)) :=
  ((ha.view h.room.one).move (hj.addr.mul h.stride h.room)).move
    (hs.addr.mul h.row h.room)

theorem Reader.selectE (ha : Reader e a) (hb : Reader e b) :
    Know e (fun i => Meet.Atlas.selectE (a i) (b i)) :=
  (ha.nat (Know.zero e)).max (hb.nat (Know.zero e))

theorem AtlasStats.query (h : AtlasStats (e.showing l) p) (ha : Reader (e.showing l) a)
    (hb : Reader (e.showing l) b) (hv : Instant (e.showing l) v) (hs : Know (e.showing l) s)
    (hd : Scratch e l n) (hl : ∀ i, 0<l i)
    (ht : ∀ i, ((p i).query (a i) (b i) (s i) (v i)).time ≤ n i)
    (hx : ∀ i, Agrees (p i).words (a i) ((p i).write (x i)))
    (hy : ∀ i, Agrees (p i).words (b i) ((p i).write (y i)))
    (sx : ∀ i, (p i).small (x i)) (sy : ∀ i, (p i).small (y i))
    (hh : ∀ i, s i<(p i).seeds) :
    Eval e (fun i => ((p i).query (a i) (b i) (s i) (v i)).val)
      (fun i => (p i).t + ((p i).query (a i) (b i) (s i) (v i)).time) := by
  have hj := ha.selectE hb
  have he : ∀ i, Meet.Atlas.selectE (a i) (b i)≤5*(p i).r := by
    intro i
    rw [Meet.Atlas.selectE,left_part (hx i) _ (by decide),left_part (hy i) _ (by decide)]
    exact Nat.max_le.mpr ⟨Meet.Atlas.e_le (sx i),Meet.Atlas.e_le (sy i)⟩
  have hm := (h.index hj).query (h.atSeed ha hj hs) (h.atSeed hb hj hs)
    hv hd hl (fun i => Nat.le_trans (Nat.le_add_left _ 128) (ht i))
    (fun i => Meet.Atlas.atSeed_ok (hx i) (he i) (hh i))
    (fun i => Meet.Atlas.atSeed_ok (hy i) (he i) (hh i))
  exact hm.mono (fun i => Nat.add_le_add_left (Nat.le_add_left _ 128) _)

end RangeMode.AG
