module

public import RangeMode.AgRaces

@[expose] public section

namespace RangeMode.AG
open Thin Digits Probe Packed Deep Fringe Ladder

variable {I : Type} {e : Env I} {a : I → Band.Params} {m : I → Mem}
  {x y z i j c d : I → Nat}

theorem Scalars.kD (s : Scalars e a) :
    Know e (fun i => (a i).core.b.p.D) := s.d.congr (fun i => (a i).dim.symm)

theorem Scalars.mapWords (s : Scalars e a) :
    Addr e (fun i => Dense.mapWords (a i).core) :=
  s.Z.addr.mul (s.G.addr.mul s.kD.addr s.room) s.room

theorem Scalars.fields (s : Scalars e a) :
    Addr e (fun i => Dense.fieldWords (a i).core) :=
  (s.G.addr.mul s.kD.addr s.room).add (s.mapWords.add s.mapWords s.room) s.room

theorem Scalars.col (s : Scalars e a) (hc : Know e c) :
    Know e (fun i => Dense.col (a i).core (c i)) :=
  ((hc.div s.R).div s.R).div (s.lit 4 (by decide))

theorem Scalars.anchor (s : Scalars e a) (hi : Know e i) :
    Know e (fun j => (a j).core.b.anchor (i j)) := hi.div s.M

theorem Scalars.dense_tag (s : Scalars e a) (hm : Reader e m)
    (hx : Know e x) (hy : Know e y) :
    Know e (fun i => (Dense.read (a i).core (m i)).tag (x i) (y i)) :=
  (hm.move (hx.addr.mul s.kD.addr s.room)).nat hy

theorem Scalars.dense_map (s : Scalars e a) (hm : Reader e m)
    (hx : Know e x) (hy : Know e y) (hz : Addr e z) :
    Know e (fun i => Dense.readMap (a i).core (m i) (x i) (y i) (z i)) := by
  have r := hm.move (hx.addr.mul (s.G.addr.mul s.kD.addr s.room) s.room)
  exact ((r.move (hy.addr.mul s.kD.addr s.room)).atAddr hz).pos

theorem Scalars.dense_rank (s : Scalars e a) (hm : Reader e m)
    (hx : Know e x) (hy : Know e y) (hz : Know e z) :
    Know e (fun i => (Dense.read (a i).core (m i)).position (x i) (y i) (z i)) :=
  s.dense_map (hm.move (s.G.addr.mul s.kD.addr s.room)) hx hy hz.addr

theorem Scalars.dense_key (s : Scalars e a) (hm : Reader e m)
    (hx : Know e x) (hy : Know e y) (hz : Addr e z) :
    Know e (fun i => (Dense.read (a i).core (m i)).key (x i) (y i) (z i)) :=
  s.dense_map ((hm.move (s.G.addr.mul s.kD.addr s.room)).move s.mapWords) hx hy hz

theorem Scalars.which (s : Scalars e a) (hm : Reader e m)
    (hc : Know e c) (hj : Know e j) (hd : Know e d) :
    Instant e (fun i r => (Dense.read (a i).core (m i)).key
      (Dense.col (a i).core (c i)) ((a i).core.b.anchor (j i)) (Digits.pair (a i).E (d i) r)) := by
  constructor
  intro J g f r hf hr
  exact (s.pull hf).dense_key (hm.pull hf) ((s.col hc).pull hf) ((s.anchor hj).pull hf)
    ((hd.pull hf).addr.pair hr.addr (s.E.pull hf).addr (s.room.pull hf))

end RangeMode.AG
