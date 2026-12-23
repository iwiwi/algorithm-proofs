module
public import Two.Frontier.BothFlow

@[expose] public section
namespace Two
open Keys

namespace Parcel

def Safe (P : Int) (p : Parcel) := Inside P p.keys ∧ p.keys.size ≤ p.mass

variable {P : Int} {a b : Parcel} {s : Keys}

theorem Safe.mix (x : a.Safe P) (y : b.Safe P) : (a.mix b).Safe P :=
  ⟨x.1.union y.1,Nat.le_trans (card_union ..) (Nat.add_le_add x.2 y.2)⟩

theorem Safe.image (hp : 0 < P) (f : Int → Int) (s : Keys) :
    (Parcel.image P f s).Safe P :=
  ⟨transmit_inside hp _ _,Nat.le_refl _⟩

theorem Safe.paired (hp : 0 < P) (f g : Int → Int) (s : Keys) :
    (Parcel.paired P f g s).Safe P :=
  ⟨transmit_inside hp _ _,Nat.le_add_right ..⟩

theorem Safe.bank (h : Inside P s) : (Parcel.bank s).Safe P :=
  ⟨h,Nat.le_refl _⟩

theorem Safe.here (h : a.Safe P) : Ready P a a.keys :=
  ⟨h.1,fun _ => id⟩

theorem Safe.put (h : a.Safe P) (n : Inside P s) : Ready P a (s.union a.keys) :=
  ⟨n.union h.1,fun _ e => (mem_union ..).mpr (.inr e)⟩

theorem Ready.mix (h : Ready P (a.mix b) s) : Ready P a s ∧ Ready P b s :=
  ⟨⟨h.1,fun _ m => h.2 _ ((mem_union ..).mpr (.inl m))⟩,
    ⟨h.1,fun _ m => h.2 _ ((mem_union ..).mpr (.inr m))⟩⟩

theorem Ready.pass (h : Ready P a s) {x : Int} (v : repeats P a.keys x) :
    repeats P s x := h.2 _ v

end Parcel

namespace Duo
open Parcel

structure Shipment where
  base : Parcel
  mid : Parcel
  endpts : Parcel

def Shipment.keys (u : Shipment) : Book := ⟨u.base.keys,u.mid.keys,u.endpts.keys⟩

def Book.feed (v : Book) (u : Shipment) : Book :=
  ⟨v.base.union u.base.keys,v.mid.union u.mid.keys,v.endpts.union u.endpts.keys⟩

def Shipment.Safe (P : Int) (u : Shipment) :=
  u.base.Safe P ∧ u.mid.Safe P ∧ u.endpts.Safe P

def Shipment.Ready (P : Int) (u : Shipment) (b : Book) :=
  Parcel.Ready P u.base b.base ∧ Parcel.Ready P u.mid b.mid ∧
  Parcel.Ready P u.endpts b.endpts

def ship (P : Int) (a b B : Duo) (l r : Book) : Shipment :=
  let atLast := through P a B
  let via := fun t => paired P (fun x => b.f (atLast x)) (fun x => b.d (atLast x)) t
  ⟨(image P b.f l.base).mix (bank r.base),
   ((image P B.f l.mid).mix (bank r.mid)).mix
     (image P (fun x => B.f (through P a b x)) r.base),
   ((((((image P b.f l.endpts).mix (bank r.endpts)).mix
      (paired P b.f b.d l.base)).mix
      (paired P (fun x => b.f (prev P a x)) (fun x => b.d (prev P a x)) l.base)).mix
      (via r.base)).mix (via r.mid)).mix (bank r.base)⟩

variable {P : Int} {a b B : Duo} {l r t : Book} {u : Shipment}

theorem Shipment.Safe.here (v : Safe P u) : u.Ready P u.keys :=
  ⟨v.1.here,v.2.1.here,v.2.2.here⟩

theorem Shipment.Safe.put (v : Safe P u) (h : t.Valid P) : u.Ready P (t.feed u) :=
  ⟨v.1.put h.1,v.2.1.put h.2.1,v.2.2.put h.2.2⟩

theorem Shipment.Ready.valid (v : Ready P u t) : t.Valid P :=
  ⟨v.1.1,v.2.1.1,v.2.2.1⟩

theorem ship_safe (hp : 0 < P) (a b B : Duo) (l : Book) (v : r.Valid P) :
    (ship P a b B l r).Safe P :=
  ⟨(Safe.image hp ..).mix (Safe.bank v.1),
    ((Safe.image hp ..).mix (Safe.bank v.2.1)).mix (Safe.image hp ..),
    ((((((Safe.image hp ..).mix (Safe.bank v.2.2)).mix
      (Safe.paired hp ..)).mix (Safe.paired hp ..)).mix
      (Safe.paired hp ..)).mix (Safe.paired hp ..)).mix (Safe.bank v.1)⟩

theorem shipment (hp : 0 < P) (i : a.Ok P) (j : b.Ok P) (k : B.Ok P)
    (v : (ship P a b B l r).Ready P t) : Feeds P a b B l r t := by
  simp only [Shipment.Ready,ship] at v
  obtain ⟨x,y⟩ := v.1.mix
  obtain ⟨z,w⟩ := v.2.1.mix
  obtain ⟨s,p⟩ := v.2.2.mix
  obtain ⟨s,q⟩ := s.mix
  obtain ⟨s,h⟩ := s.mix
  obtain ⟨s,f⟩ := s.mix
  obtain ⟨s,d⟩ := s.mix
  exact ⟨fun _ e => x.pass (trans_hit j.base e),fun _ e => y.pass e,
    fun _ e => z.mix.1.pass (trans_hit k.base e),fun _ e => z.mix.2.pass e,
    fun _ e => w.pass (trans_hit ((i.through hp j).cat k.base) e),
    fun _ e => s.mix.1.pass (trans_hit j.base e),fun _ e => s.mix.2.pass e,
    fun _ e => d.pass (trans_hit j.high e),
    fun _ e => f.pass (trans_hit ((i.prev hp).cat j.high) e),
    fun _ e => e.elim (fun a => h.pass (trans_hit ((i.through hp k).cat j.high) a))
      (fun a => q.pass (trans_hit ((i.through hp k).cat j.high) a)),
    fun _ e => p.pass e⟩

end Duo
end Two
