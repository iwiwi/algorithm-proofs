module
public import Two.Frontier.Shipping

@[expose] public section
namespace Two
open Keys Duo

namespace Change

def Still (P : Int) (f : Line) (n : Nat) :=
  ∃ k, f.Motion P k ∧ k.size ≤ n

variable {P : Int} {f g : Line} {s : Change Keys} {n m : Nat} {a : Change Duo} {l : Book}

theorem Still.before (hp : 0 < P) (u : Still P f n) (v : Still P g m) :
    Still P (f.before g) (m+n) := by
  obtain ⟨_,p,b⟩ := u
  obtain ⟨_,q,c⟩ := v
  exact ⟨_,p.before hp q,Nat.le_trans (joined_size ..) (Nat.add_le_add c b)⟩

theorem Still.fixed {h : Int → Int} (u : Circle P h) : Still P (same h) 0 :=
  ⟨empty,⟨u,u,fun _ m => (not_mem _ m).elim,fun _ n => (n rfl).elim⟩,Nat.le_refl _⟩

theorem Still.sent (hp : 0 < P) (u : Still P f n) (q : s.Grows P) :
    Parcel.Covers P (Parcel.image P f.src s.src) (Parcel.image P f.dst s.dst) (5*n) := by
  obtain ⟨_,p,b⟩ := u
  exact (Parcel.sent hp (p.onKeys q)).up (Nat.mul_le_mul_left _ b)

theorem Decrease.free (u : a.Decrease P l) : Still P a.lo l.base.size :=
  ⟨_,u.front,Nat.le_refl _⟩

theorem Decrease.flip (hp : 0 < P) (u : a.Decrease P l) :
    Still P (a.lo.inv P) l.base.size :=
  ⟨_,u.reverse hp,transmit_size ..⟩

theorem Decrease.round (hp : 0 < P) (u : a.Decrease P l) :
    Still P (a.lo.map (floorOut P)) (2*l.base.size) := by
  rw [Nat.two_mul]; exact (u.flip hp).before hp u.free

theorem Decrease.paired (hp : 0 < P) (u : a.Decrease P l) (v : Still P f n)
    (q : s.Grows P) :
    Parcel.Covers P (Parcel.paired P (fun x => a.src.f (f.src x))
      (fun x => a.src.d (f.src x)) s.src)
      (Parcel.paired P (fun x => a.dst.f (f.dst x)) (fun x => a.dst.d (f.dst x)) s.dst)
      (60*(l.weight+n)) := by
  obtain ⟨_,p,b⟩ := v
  exact ((u.pairFwd hp q p).covers hp).up
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left b _))

end Change

namespace Duo
open Change

def changing (P : Int) (a b B : Change Duo) (l r : Change Book) : Change Shipment :=
  ⟨ship P a.src b.src B.src l.src r.src,ship P a.dst b.dst B.dst l.dst r.dst⟩

def toll (u v w : Book) := 1000*(u.weight+v.weight+w.weight)

theorem ship_motion {P : Int} {a b B : Change Duo} {l r : Change Book} {u v w : Book}
    (hp : 0 < P) (x : a.Decrease P u) (y : b.Decrease P v) (z : B.Decrease P w)
    (e : Book.Spread P l) (h : Book.Spread P r) :
    Shipment.Transfer P (changing P a b B l r) (toll u v w) := by
  have k := y.free
  have i := z.free
  have o := ((y.flip hp).before hp (x.round hp)).before hp i
  have j := (z.flip hp).before hp (x.round hp)
  have t : Still P (same (fun x => x-1)) 0 :=
    .fixed ⟨fun _ => by omega, fun _ _ _ => by omega⟩
  have d := t.before hp (x.round hp)
  have f : Still P (same id) 0 := .fixed (Circle.id _)
  refine ⟨((k.sent hp e.1).mix (Parcel.kept h.1)).up ?_,
    (((i.sent hp e.2.1).mix (Parcel.kept h.2.1)).mix (o.sent hp h.1)).up ?_,
    (((((((k.sent hp e.2.2).mix (Parcel.kept h.2.2)).mix
      (y.paired hp f e.1)).mix (y.paired hp d e.1)).mix
      (y.paired hp j h.1)).mix (y.paired hp j h.2.1)).mix (Parcel.kept h.1)).up ?_⟩
  all_goals unfold toll Book.weight; omega

end Duo
end Two
