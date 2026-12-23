module
public import Two.Frontier.Placards

@[expose] public section

variable {δ : Nat}
namespace Two
open Keys Duo Change

namespace Duo

def shifting (P : Int) (a b : Change Duo) (v : Line) (l r : Change Marks) :
    Change Shipment :=
  ⟨placards P a.src b.src v.src l.src r.src,placards P a.dst b.dst v.dst l.dst r.dst⟩

def levy (x y : Book) (k : Nat) := 1000*(x.weight+y.weight+k)

theorem shift_motion {P : Int} {a b : Change Duo} {v : Line} {k : Nat}
    {l r : Change Marks} {x y : Book} (hp : 0 < P)
    (m : a.Decrease P x) (n : b.Decrease P y) (u : v.Still P k)
    (p : Marks.Spread P l) (q : Marks.Spread P r) :
    Shipment.Transfer P (shifting P a b v l r) (levy x y k) := by
  have s := n.free
  have o := ((n.flip hp).before hp (m.round hp)).before hp u
  have f : Still P (same id) 0 := .fixed (Circle.id _)
  refine ⟨((s.sent hp p.1).mix (Parcel.kept q.1)).up ?_,
    ((((s.sent hp p.2.1).mix (Parcel.kept q.2.1)).mix (n.paired hp f p.1)).mix
      (Parcel.kept q.1)).up ?_,
    ((((u.sent hp p.2.2).mix (Parcel.kept q.2.2)).mix
      ((s.before hp o).sent hp p.1)).mix (o.sent hp q.1)).up ?_⟩
  all_goals unfold levy Book.weight; omega

end Duo

namespace Machine

structure Signs (δ : Nat) (D : Context I) (m : I → Nat) (P : I → Int)
    (s : I → Change Marks) where
  low : Register δ D m P (fun i => (s i).map Marks.fronts)
  high : Register δ D m P (fun i => (s i).map Marks.high)
  mid : Register δ D m P (fun i => (s i).map Marks.middle)

variable {I J : Type} {D : Context I} {E : Context J} {e : J → I}
  {m n k : I → Nat} {P : I → Int} {a b : I → Change Duo} {v : I → Line}
  {x y : I → Book} {l r : I → Change Marks}

def Signs.atCtx (h : Signs δ D m P l) (t : Access E D e) :
    Signs δ E (fun j => m (e j)) (fun j => P (e j)) (fun j => l (e j)) :=
  ⟨h.low.atCtx t,h.high.atCtx t,h.mid.atCtx t⟩

def Signs.adjust (h : Signs δ D m P l) (t : Budget D n m) :
    Signs δ D n P l :=
  ⟨h.low.adjust t,h.high.adjust t,h.mid.adjust t⟩

def Signs.transfer (f : PulseFlow δ D m P a x) (g : PulseFlow δ D m P b y)
    (z : Sweep δ D m P v k) (p : Signs δ D m P l) (q : Signs δ D m P r) :
    Delivery δ D m P (fun i => shifting (P i) (a i) (b i) (v i) (l i) (r i))
      (fun i => levy (x i) (y i) (k i)) := by
  have s := g.base
  have o := (g.inv.before f.floor).before z
  have u := Sweep.plain f.per f.events.base.pos
  refine ⟨((s.provide p.low).mix q.low.kept).up ?_,
    ((((s.provide p.high).mix q.high.kept).mix (g.forward u p.low)).mix q.low.kept).up ?_,
    ((((z.provide p.mid).mix q.mid.kept).mix
      ((s.before o).provide p.low)).mix (o.provide q.low)).up ?_⟩
  all_goals intro i; unfold levy Book.weight; omega

end Machine
end Two
