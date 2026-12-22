module
public import Reach.RimBands

@[expose] public section

/-! The circular incidence word has neither three common
spokes nor four distinct alternating spokes. -/
namespace Reach.Wagner
open Flux Tape
variable {V X : Type} {G : Rel V} {a b : V}

def common (L R : PredV X) (x : X) := L x ∧ R x

def triad (f : X → X) (L R : PredV X) (x : X) :=
  ∃ y z i j k, Ring f x (x::i ++ y::j ++ z::k) ∧
    common L R x ∧ common L R y ∧ common L R z

def crossing (f : X → X) (L R : PredV X) (x : X) :=
  ∃ y z w i j k l, Ring f x (x::i ++ y::j ++ z::k ++ w::l) ∧ L x ∧ R y ∧ L z ∧ R w

namespace Hub
variable (h : Hub G a b) (d : Drawing (contract G a b)) {x : d.X}
include h

theorem no_triad (g : multiple d) (u : d.p x = a) :
    ¬ triad d.s.r (wants d a) (wants d b) x := by
  rintro ⟨y,z,i,j,k,t,m,n,q⟩
  obtain ⟨ij,ik,jk⟩ := split_lists t.once
  have e := t.line
  rw [List.append_assoc] at e
  obtain ⟨li,v⟩ := line_until (l:=x::i) (y:=y) (k:=j ++ z::k) e
  obtain ⟨lj,lk⟩ := line_until (l:=y::j) v
  have uy := line_end d u li
  have uz := line_end d uy lj
  have si := line_spokes d u li
  have sj := line_spokes d uy lj
  have sk := line_spokes d uz lk
  exact forbid5 h.sym h.ok h.choose.1 h.ab
    (h.band_piece d g u li) (h.band_piece d g uy lj) (h.band_piece d g uz lk)
    (h.band_apart d si sj ij) (h.band_apart d si sk ik) (h.band_apart d sj sk jk)
    (h.band_spoke d g u m.1 i) (h.band_spoke d g uy n.1 j) (h.band_spoke d g uz q.1 k)
    (h.band_spoke d g u m.2 i) (h.band_spoke d g uy n.2 j) (h.band_spoke d g uz q.2 k)
    (h.band_contact d g u li j) ((h.band_contact d g uz lk i).rev h.sym)
    (h.band_contact d g uy lj k)

theorem no_crossing (g : multiple d) (u : d.p x = a) :
    ¬ crossing d.s.r (wants d a) (wants d b) x := by
  rintro ⟨y,z,w,i,j,k,l,t,m,n,q,r⟩
  obtain ⟨ij,ik,il,jk,jl,kl⟩ := split_four t.once
  have e := t.line
  simp only [List.append_assoc] at e
  obtain ⟨li,v⟩ := line_until (l:=x::i) (y:=y) (k:=j ++ (z::k ++ w::l)) e
  obtain ⟨lj,v⟩ := line_until (l:=y::j) (y:=z) (k:=k ++ w::l) v
  obtain ⟨lk,ll⟩ := line_until (l:=z::k) v
  have uy := line_end d u li
  have uz := line_end d uy lj
  have uw := line_end d uz lk
  have si := line_spokes d u li
  have sj := line_spokes d uy lj
  have sk := line_spokes d uz lk
  have sl := line_spokes d uw ll
  exact forbid6 h.sym h.ok h.choose.1 h.ab
    (h.band_piece d g u li) (h.band_piece d g uy lj) (h.band_piece d g uz lk)
    (h.band_piece d g uw ll) (h.band_apart d si sj ij) (h.band_apart d si sk ik)
    (h.band_apart d si sl il) (h.band_apart d sj sk jk) (h.band_apart d sj sl jl)
    (h.band_apart d sk sl kl)
    (h.band_spoke d g u m i) (h.band_spoke d g uz q k)
    (h.band_spoke d g uy n j) (h.band_spoke d g uw r l)
    (h.band_contact d g u li j) ((h.band_contact d g uw ll i).rev h.sym)
    (h.band_contact d g uy lj k) (h.band_contact d g uz lk l)

end Hub
end Reach.Wagner
