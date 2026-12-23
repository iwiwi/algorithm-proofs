module
public import Two.Frontier.MovingSigns

@[expose] public section
namespace Two
open Keys Duo

namespace Change

structure Lifted (P : Int) (f : Line) (k : Keys) : Prop where
  start : Circle P f.src
  stop : Circle P f.dst
  safe : Inside P k
  moves : Release P k f.src f.dst

def crossBoth (P : Int) (f g : Line) :=
  f.zip g (cross P)

def over (f g : Line) : Line := f.zip g (fun a b x => max (a x) (b x))

def faded (P : Int) (f g : Int → Int) (s : Keys) :=
  (transmit P (cross P f g) s).size

def venue (P : Int) (f g : Int → Int) (s u : Keys) :=
  faded P f g s+faded P g f u

def wave (P : Int) (f g : Line) (s u : Change Keys) (k l : Keys) :=
  passSet P f.src f.dst g.src g.dst k l s.src s.dst u.src u.dst

def fare (P : Int) (f g : Line) (s u : Change Keys) (k l : Keys) :=
  venue P f.dst g.dst s.dst u.dst + 20*(k.size+l.size) -
    venue P f.src g.src s.src u.src

variable {P : Int} {f g : Line} {k l : Keys} {s u : Change Keys}

theorem Lifted.motion (x : Lifted P f k) : f.Motion P k :=
  ⟨x.start,x.stop,x.safe,x.moves.whereAt⟩

theorem Lifted.inverse (hp : 0 < P) (x : Lifted P f k) :
    (f.inv P).Motion P (transmit P (adj P f.src) k) :=
  ⟨x.start.adjoint hp,x.stop.adjoint hp,transmit_inside hp _ _,
    ShiftOn.adj hp x.start x.stop x.moves⟩

theorem Lifted.cross (hp : 0 < P) (x : Lifted P f k) (y : Lifted P g l) :
    (f.crossBoth P g).Motion P (shiftCross P f.src g.src k l) :=
  ⟨cross_circle hp x.start y.start,cross_circle hp x.stop y.stop,
    (x.safe.union y.safe).union (transmit_inside hp _ _),
    x.moves.crossShift hp x.start y.start y.stop y.moves⟩

theorem Lifted.pass (hp : 0 < P) (x : Lifted P f k) (y : Lifted P g l) (h : s.Grows P) :
    Inside P (passing P f.src f.dst g.src g.dst k l s.src s.dst) ∧
    (passing P f.src f.dst g.src g.dst k l s.src s.dst).size +
      faded P f.src g.src s.src ≤ faded P f.dst g.dst s.dst + 4*(k.size+l.size) ∧
    s.price P (f.crossBoth P g) (shiftCross P f.src g.src k l) +
      faded P f.src g.src s.src ≤ faded P f.dst g.dst s.dst + 10*(k.size+l.size) := by
  have b := (x.cross hp y).onKeys h
  have d : (shiftCross P f.src g.src k l).size ≤ k.size+2*l.size := by
    have := card_union k l
    have := card_union (k.union l) (transmit P (Two.cross P f.src g.src) l)
    have := transmit_size P (Two.cross P f.src g.src) l
    unfold shiftCross; omega
  refine ⟨((x.safe.union y.safe).union (transmit_inside hp _ _)).union
    (fun _ e => transmit_inside hp _ _ _ ((mem_diff ..).mp e).1),?_,?_⟩
  · have q := b.before
    let r := transmit P (fun w => g.src (adj P f.src w)) k
    have r₀ : r.size ≤ k.size := transmit_size ..
    have := card_union k l
    have := card_union (k.union l) r
    have := card_union ((k.union l).union r) (gain P s.src s.dst
      (Two.cross P f.src g.src) (Two.cross P f.dst g.dst))
    simp only [faded,flow,zip,crossBoth,passing,r] at *
    omega
  · have := (b.price hp).2
    simp only [faded,zip,crossBoth] at *
    omega

theorem Lifted.top (hp : 0 < P) (x : Lifted P f k) (y : Lifted P g l)
    (h : s.Grows P) (j : u.Grows P)
    (lo : ∀ z, g.dst z < f.dst z → repeats P s.dst (g.dst z))
    (hi : ∀ z, f.dst z < g.dst z → repeats P u.dst (f.dst z)) :
    Lifted P (f.over g) (wave P f g s u k l) :=
  ⟨x.start.max y.start,x.stop.max y.stop,
    (x.pass hp y h).1.union (y.pass hp x j).1,
    x.moves.max hp h.1 j.1 x.start x.stop y.start y.stop y.moves lo hi⟩

theorem Lifted.rates (hp : 0 < P) (x : Lifted P f k) (y : Lifted P g l)
    (h : s.Grows P) (j : u.Grows P) :
    let w := fare P f g s u k l
    w + venue P f.src g.src s.src u.src =
      venue P f.dst g.dst s.dst u.dst+20*(k.size+l.size) ∧
    (wave P f g s u k l).size ≤ w ∧
    s.price P (f.crossBoth P g) (shiftCross P f.src g.src k l) +
      u.price P (g.crossBoth P f) (shiftCross P g.src f.src l k) ≤ w := by
  have := (x.pass hp y h).2
  have := (y.pass hp x j).2
  have := card_union (passing P f.src f.dst g.src g.dst k l s.src s.dst)
    (passing P g.src g.dst f.src f.dst l k u.src u.dst)
  simp only [wave,passSet,fare,venue]
  omega

theorem venue_le (P : Int) (f g : Int → Int) (s u : Keys) :
    venue P f g s u ≤ s.size+u.size :=
  Nat.add_le_add (transmit_size ..) (transmit_size ..)

end Change
end Two
