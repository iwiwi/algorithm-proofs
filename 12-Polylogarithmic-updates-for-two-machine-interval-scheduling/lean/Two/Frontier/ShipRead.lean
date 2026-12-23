module
public import Two.Frontier.ShipMotion

@[expose] public section

variable {δ : Nat}
namespace Two.Machine
open Keys Duo Change

structure Books (δ : Nat) (D : Context I) (m : I → Nat) (P : I → Int)
    (s : I → Change Book) where
  base : Register δ D m P (fun i => (s i).map Book.base)
  mid : Register δ D m P (fun i => (s i).map Book.mid)
  side : Register δ D m P (fun i => (s i).map Book.endpts)

structure Delivery (δ : Nat) (D : Context I) (m : I → Nat) (P : I → Int)
    (s : I → Change Shipment) (p : I → Nat) where
  base : Supply δ D m P (fun i => (s i).src.base) (fun i => (s i).dst.base) p
  mid : Supply δ D m P (fun i => (s i).src.mid) (fun i => (s i).dst.mid) p
  side : Supply δ D m P (fun i => (s i).src.endpts) (fun i => (s i).dst.endpts) p

variable {I J : Type} {D : Context I} {E : Context J} {e : J → I}
  {m n : I → Nat} {P : I → Int} {a b B : I → Change Duo}
  {u v w : I → Book} {l r : I → Change Book}

def Books.atCtx (h : Books δ D m P l) (t : Access E D e) :
    Books δ E (fun j => m (e j)) (fun j => P (e j)) (fun j => l (e j)) :=
  ⟨h.base.atCtx t,h.mid.atCtx t,h.side.atCtx t⟩

def Books.adjust (h : Books δ D m P l) (t : Budget D n m) :
    Books δ D n P l :=
  ⟨h.base.adjust t,h.mid.adjust t,h.side.adjust t⟩

def Books.transfer (x : PulseFlow δ D m P a u) (y : PulseFlow δ D m P b v)
    (z : PulseFlow δ D m P B w) (q : Books δ D m P l) (h : Books δ D m P r) :
    Delivery δ D m P (fun i => changing (P i) (a i) (b i) (B i) (l i) (r i))
      (fun i => toll (u i) (v i) (w i)) := by
  have k := y.base
  have i := z.base
  have o := (y.inv.before x.floor).before i
  have j := z.inv.before x.floor
  have d := (Sweep.prev x.per x.events.base.pos).before x.floor
  have f := Sweep.plain x.per x.events.base.pos
  refine ⟨((k.provide q.base).mix h.base.kept).up ?_,
    (((i.provide q.mid).mix h.mid.kept).mix (o.provide h.base)).up ?_,
    (((((((k.provide q.side).mix h.side.kept).mix
      (y.forward f q.base)).mix (y.forward d q.base)).mix
      (y.forward j h.base)).mix (y.forward j h.mid)).mix h.base.kept).up ?_⟩
  all_goals intro j; unfold toll Book.weight; omega

def BookStores (δ : Nat) (D : Context I) (l : I → Book) :=
  SetRead δ D (fun i => (l i).base) × SetRead δ D (fun i => (l i).mid) ×
  SetRead δ D (fun i => (l i).endpts)

def BookDelta (s : Change Book) : Book :=
  ⟨s.dst.base.diff s.src.base,s.dst.mid.diff s.src.mid,s.dst.endpts.diff s.src.endpts⟩

def Delivery.deposit {s : I → Change Shipment} (h : Delivery δ D m P s n)
    (c : Budget D m (fun i => Shipment.cash (s i) (n i)))
    (old : BookStores δ D u) (v : ∀ i, (s i).src.Ready (P i) (u i)) :
    BookBatch δ D m (fun i => BookDelta ⟨u i,(u i).feed (s i).dst⟩) :=
  ⟨h.base.deposit (c.smaller (by intro i; unfold Shipment.cash; omega))
    old.1 (fun _ => (v _).1),
    h.mid.deposit (c.smaller (by intro i; unfold Shipment.cash; omega))
    old.2.1 (fun _ => (v _).2.1),
    h.side.deposit (c.smaller (by intro i; unfold Shipment.cash; omega))
    old.2.2 (fun _ => (v _).2.2)⟩

def BookBatch.ship {s t : I → Book} {α β γ : I → Duo}
    (h : Period δ D P)
    (l : BookBatch δ D m s) (r : BookBatch δ D m t)
    (a : Fibre δ D P (fun i => (α i).f)) (b : Fibre δ D P (fun i => (β i).f))
    (d : Query δ D (fun i => (β i).d)) (c : Fibre δ D P (fun i => (γ i).f)) :
    BookBatch δ D m (fun i => (Duo.ship (P i) (α i) (β i) (γ i) (s i) (t i)).keys) := by
  have o : Query δ D (fun i y => (γ i).f (through (P i) (α i) (β i) y)) :=
    fun e _ y => c.forward e (a.forward e (a.upper e (b.upper e y)))
  have j : Query δ D (fun i y => (β i).d (through (P i) (α i) (γ i) y)) :=
    fun e _ y => d e (a.forward e (a.upper e (c.upper e y)))
  have f : Query δ D (fun i y => (β i).d (prev (P i) (α i) y)) :=
    fun e _ y => d e (a.forward e (a.upper e (y.sub (Word.int _ 1))))
  constructor
  · exact (l.base.transmit h (f:=fun i => (β i).f) b.forward).union r.base
  · exact ((l.mid.transmit h (f:=fun i => (γ i).f) c.forward).union r.mid).union (r.base.transmit h (f:=fun i => fun y => (γ i).f (through (P i) (α i) (β i) y)) o)
  · have out := ((((((l.side.transmit h (f:=fun i => (β i).f) b.forward).union r.side).union (l.base.transmit h (f:=fun i => (β i).d) d)).union
      (l.base.transmit h (f:=fun i => fun y => (β i).d (prev (P i) (α i) y)) f)).union (r.base.transmit h (f:=fun i => fun y => (β i).d (through (P i) (α i) (γ i) y)) j)).union (r.mid.transmit h (f:=fun i => fun y => (β i).d (through (P i) (α i) (γ i) y)) j)).union r.base
    refine out.eq ?_
    intro i
    simp only [Duo.ship,Shipment.keys,Parcel.mix,Parcel.paired,Parcel.image,Parcel.bank]

end Two.Machine
