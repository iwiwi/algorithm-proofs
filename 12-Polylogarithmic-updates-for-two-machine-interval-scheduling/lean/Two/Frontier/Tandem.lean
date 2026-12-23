module
public import Two.Frontier.Sending

@[expose] public section
namespace Two
open Keys

namespace Change

def fresh (P : Int) (s : Change Keys) (f : Change (Int → Int)) :=
  gain P s.src s.dst f.src f.dst

structure Joint (P : Int) (s : Change Keys) (f g : Change (Int → Int))
    (k l : Keys) (toll : Nat) : Prop where
  one : s.Partial P f k
  two : s.Partial P g l
  tollBound : 50*k.size + 5*l.size ≤ toll + 5*(s.fresh P f).size

variable {P : Int} {s : Change Keys} {f g : Change (Int → Int)} {k l : Keys} {n : Nat}

def ticket (P : Int) (s : Change Keys) (f g : Change (Int → Int)) (n : Nat) :=
  (Parcel.paired P f.src g.src s.src).cash (Parcel.paired P f.dst g.dst s.dst) n

theorem Joint.ticket (hp : 0 < P) (h : s.Joint P f g k l n) :
    s.price P f k + s.price P g l ≤ s.ticket P f g n ∧
    s.ticket P f g n + (Parcel.paired P f.src g.src s.src).mass =
      (Parcel.paired P f.dst g.dst s.dst).mass + n := by
  have a := h.tollBound
  have b := h.one.before
  have c := (h.one.price hp).2
  have d := (h.two.price hp).2
  simp only [flow,zip] at b
  unfold fresh at a
  simp only [Change.ticket,Parcel.cash,Parcel.paired]
  omega

theorem Joint.covers (hp : 0 < P) (h : s.Joint P f g k l n) :
    Parcel.Covers P (Parcel.paired P f.src g.src s.src)
      (Parcel.paired P f.dst g.dst s.dst) n := by
  refine ⟨transmit_inside hp _ _,transmit_inside hp _ _,?_⟩
  have e := h.ticket hp
  have b := h.two.before
  have c := (h.two.price hp).2
  unfold gain at b
  simp only [flow,zip] at b
  simp only [Parcel.paired] at *
  omega


end Change
end Two
