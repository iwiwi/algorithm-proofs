module

public import Diameter.Toward

@[expose] public section

/-!
# Constructing a closed patch and querying its columns
-/

namespace Diameter.Opening

open Planar.QCircuit Growth Live

variable {X Y F : Type} {G : Layout X Y} {u : Patch G} {face : Y → F}
  {n h f k : Nat} {p : u.p.F} {o : Origin G}

structure Compact (u : Patch G) (face : Y → F) (n : Nat) (o : Origin G) (k : Nat) where
  r : Gallery u face n
  ps : List (Packet r o k)
  all : covers ps
  count : ps.length = u.p.holes
  vs : Enumeration (Live o u)
  es : List (Seeded.Edge (Live o u))
  eq : es = (augment ps).out

namespace Compact

variable (S : G.Sphere face n h f) (q : Compact u face n o k)

def make (S : G.Sphere face n h f) (o : Origin G) (u : Patch G)
    (op : space n h f k) : Meter (Compact u face n o k) :=
  have j := dart_bound u S.darts
  have t := u.p.vertices
  let r := Gallery.build u S op
  let a := Packet.all S r.out o op
  let v := Live.vertices o u (k:=k) (by unfold space at op; omega)
  let e := augment a.out
  ⟨⟨r.out,a.out,fun _ b => Packet.full S op b,Packet.count S op,v.out,e.out,rfl⟩,
    r.work+a.work+v.work+e.work+5⟩

noncomputable def fee (u : Patch G) (n h f k H : Nat) :=
  Gallery.fee u n h f k+(4*u.p.f+4+(1+(2+(base k^48*H+2))*u.p.holes))+
  Enumeration.fee u.p.n k + Live.charge u k + 5

theorem bill (op : space n h f k) {H : Nat} (big : n+h+f+1 ≤ H) :
    (make S o u op).work ≤ fee u n h f k H := by
  unfold make
  dsimp only
  apply Nat.add_le_add_right
  apply Nat.add_le_add _ (bill_augment (Packet.count S op)).2
  apply Nat.add_le_add _ (Enumeration.filtered_cost ..)
  exact Nat.add_le_add (Gallery.cost S op) (Packet.cost S op big)

theorem length : q.es.length ≤ Live.cap u := by
  rw [q.eq]
  exact (bill_augment q.count).1

theorem order : q.vs.n ≤ u.p.h := Nat.le_trans (Live.bound _) u.p.vertices

include S in
theorem exact (faithful : o.Exact) {x y : Live o u} {c : Int} :
    Shortest (Seeded.net q.es) x y c ↔ Shortest o.original (place x) (place y) c := by
  rw [q.eq]
  exact metric S faithful q.all

def toward (x : Live o u) := Seeded.toward q.vs.ix q.es x k

def read (a : Array Int) (y : Live o u) := Seeded.read q.vs.ix a y

include S in
theorem solve (faithful : o.Exact) (reach : Reaches o.original)
    (room : u.p.h+Live.cap u < 2^k) (x : Live o u) :
    let z := q.toward x
    (∀ y, Shortest o.original (place y) (place x) (q.read z.out y)) ∧
    z.work ≤ Seeded.cost u.p.h (Live.cap u) k := by
  have pos : ∀ a b c, Seeded.net q.es a b c → 0 ≤ c := by
    rw [q.eq]; exact augmented_nonneg q.all
  have ok : Reaches (Seeded.net q.es) := by
    rw [q.eq]; exact augmented_reaches S faithful reach q.all
  have l := q.length
  have r := q.order
  obtain ⟨d,w⟩ := Seeded.toward_spec q.vs.ix x pos (fun y => ok y x) (k:=k) (by omega)
  refine ⟨fun y => (q.exact S faithful).mp (d y),Nat.le_trans w ?_⟩
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ l) _)
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add r l) _))

theorem room {h : Nat} (j : u.p.h ≤ h) (cap : h+h+h*h*h < 2^k) :
    u.p.h+Live.cap u < 2^k := by
  have l : u.p.marks ≤ h := Nat.le_trans u.p.mark_bound j
  have m : u.p.holes ≤ h := Nat.le_trans (u.p.G.faces.bound _) (Nat.le_trans u.p.faces j)
  unfold Live.cap
  rw [←Nat.add_assoc]
  exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add j j)
    (Nat.mul_le_mul (Nat.mul_le_mul l l) m)) cap

end Compact
end Diameter.Opening
