module
public import Two.Frontier.BridgeW

@[expose] public section

variable {δ : Nat}
namespace Two
open Keys Duo Change Lamp

theorem Lamp.CrossTime.apply {P : Int} {x y : Lamp} {k i j : Keys} {d : Book}
    {v : Int → Int} (hp : 0 < P) (r : x.CrossTime P y d (j.union (transmit P v i)))
    (h : Parcel.Ready P (wire P v i j d y.backstop x) k) (b : Bool) :
    Release P k (x.light P b) (y.light P b) := by
  unfold wire at h
  refine r.light hp ?_ h.mix.1.mix.1.mix.1.mix.2.2 h.mix.1.mix.1.mix.2.2
    h.mix.1.mix.2.2 h.mix.2.2 b
  intro z t
  rcases (mem_union ..).mp t with t|t
  · exact h.mix.1.mix.1.mix.1.mix.1.mix.2.2 _ t
  exact h.mix.1.mix.1.mix.1.mix.1.mix.1.2 _ t

theorem Lamp.wire_motion {P : Int} {x : Change Lamp}
    {i j e : Change Keys} {d : Change Book} {v : Line} {k : Nat}
    (hp : 0 < P) (a : i.Grows P) (r : j.Grows P) (o : e.Grows P)
    (s : Book.Spread P d) (u : v.Still P k) :
    Parcel.Covers P (wire P v.src i.src j.src d.src e.src x.src)
      (wire P v.dst i.dst j.dst d.dst e.dst x.dst) (5*k+1) := by
  exact ((((((u.sent hp a).mix (Parcel.kept r)).mix (Parcel.kept s.1)).mix
    (Parcel.kept s.2.2)).mix (Parcel.kept o)).mix
    (Parcel.donate (pulse_ok hp (x.src.light P true) x.src.cap)
      (pulse_ok hp (x.dst.light P true) x.dst.cap))).up (by
        have t : (x.dst.cut P).size ≤ 1 := pulse_le ..
        unfold cut at t
        omega)

namespace Machine

variable {I : Type} {D : Context I} {m n : I → Nat} {P : I → Int}
  {i j e : I → Change Keys} {d : I → Change Book} {v : I → Line} {x : I → Change Lamp}

def wire_transfer (a : Register δ D m P i) (r : Register δ D m P j)
    (o : Register δ D m P e) (s : Books δ D m P d) (u : Sweep δ D m P v n)
    (dropped : Batch δ D m (fun t => (x t).dst.cut (P t))) :
    Supply δ D m P
      (fun t => Lamp.wire (P t) (v t).src (i t).src (j t).src (d t).src (e t).src (x t).src)
      (fun t => Lamp.wire (P t) (v t).dst (i t).dst (j t).dst (d t).dst (e t).dst (x t).dst)
      (fun t => 5*n t+1) := by
  have w := dropped.present (P:=P) (r:=fun t => (x t).src.cut (P t))
    (fun _ => pulse_ok (u.per.pos _) _ _) (fun _ => pulse_ok (u.per.pos _) _ _)
  exact ((((((u.provide a).mix r.kept).mix s.base.kept).mix s.side.kept).mix o.kept).mix
    w).up (fun t => by have h : ((x t).dst.cut (P t)).size ≤ 1 := pulse_le ..; omega)

def wire_start {x : I → Lamp} {v : I → Int → Int} {i j e : I → Keys} {d : I → Book}
    (p : Period δ D P) (a : Batch δ D m i) (r : Batch δ D m j) (o : Batch δ D m e)
    (s : BookBatch δ D m d) (u : Query δ D v) (dropped : Batch δ D m (fun t => (x t).cut (P t))) :
    Batch δ D m (fun t => (Lamp.wire (P t) (v t) (i t) (j t) (d t) (e t) (x t)).keys) := by
  have b := (((((a.transmit p u).union r).union s.base).union s.side).union o).union dropped
  refine b.eq ?_
  intro t
  simp only [Lamp.wire,Lamp.route,Parcel.mix,Parcel.bank,Parcel.loose,Parcel.image]

end Machine
end Two
