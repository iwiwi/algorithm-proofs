module
public import Two.Frontier.Offer

@[expose] public section
namespace Two.Duo
open Keys Parcel

def Book.blank : Book := ⟨empty,empty,empty⟩
def Book.Spread (P : Int) (x : Change Book) :=
  (x.map base).Grows P ∧ (x.map mid).Grows P ∧ (x.map endpts).Grows P
def Shipment.mass (x : Shipment) := x.base.mass+x.mid.mass+x.endpts.mass

def Shipment.Transfer (P : Int) (x : Change Shipment) (tax : Nat) :=
  Parcel.Covers P x.src.base x.dst.base tax ∧
  Parcel.Covers P x.src.mid x.dst.mid tax ∧
  Parcel.Covers P x.src.endpts x.dst.endpts tax

def Shipment.cash (x : Change Shipment) (tax : Nat) :=
  x.src.base.cash x.dst.base tax+x.src.mid.cash x.dst.mid tax+
  x.src.endpts.cash x.dst.endpts tax

variable {P : Int} {s : Change Shipment} {t : Nat} {r : Book} {x : Change Book}

theorem Book.Spread.start (q : Spread P x) : x.src.Valid P :=
  ⟨q.1.1,q.2.1.1,q.2.2.1⟩
theorem Book.Spread.stop (q : Spread P x) : x.dst.Valid P :=
  ⟨q.1.2.1,q.2.1.2.1,q.2.2.2.1⟩

theorem Shipment.Transfer.cash (h : Transfer P s t) :
    Shipment.cash s t+s.src.mass = s.dst.mass+3*t := by
  have := h.1.increase
  have := h.2.1.increase
  have := h.2.2.increase
  unfold Shipment.cash mass
  omega

theorem Shipment.Transfer.up (h : Transfer P s t) (v : s.src.Ready P r) :
    Book.Spread P ⟨r,r.feed s.dst⟩ :=
  ⟨v.1.increase h.1,v.2.1.increase h.2.1,v.2.2.increase h.2.2⟩

theorem Shipment.Transfer.growth (h : Transfer P s t) (v : s.src.Ready P r) :
    (r.feed s.dst).base.size+s.src.base.mass ≤ r.base.size+s.dst.base.mass+t ∧
    (r.feed s.dst).mid.size+s.src.mid.mass ≤ r.mid.size+s.dst.mid.mass+t ∧
    (r.feed s.dst).endpts.size+s.src.endpts.mass ≤ r.endpts.size+s.dst.endpts.mass+t :=
  ⟨v.1.grow h.1,v.2.1.grow h.2.1,v.2.2.grow h.2.2⟩

theorem shipping_limits (P : Int) (a b B : Duo) (l r : Book) :
    let u := ship P a b B l r
    u.base.mass ≤ l.base.size+r.base.size ∧
    u.mid.mass ≤ l.mid.size+r.mid.size+r.base.size ∧
    u.endpts.mass ≤ l.endpts.size+r.endpts.size+
      22*(l.base.size+r.base.size+r.mid.size) := by
  have := image_bound P b.f l.base
  have := image_bound P B.f l.mid
  have := image_bound P (fun x => B.f (through P a b x)) r.base
  have := image_bound P b.f l.endpts
  have := paired_bound P b.f b.d l.base
  have := paired_bound P (fun x => b.f (prev P a x)) (fun x => b.d (prev P a x)) l.base
  have := paired_bound P (fun x => b.f (through P a B x)) (fun x => b.d (through P a B x)) r.base
  have := paired_bound P (fun x => b.f (through P a B x)) (fun x => b.d (through P a B x)) r.mid
  simp only [ship,mix,bank]
  omega

theorem shipping_size (hp : 0 < P) (a b B : Duo) (l : Book) (h : r.Valid P) :
    let u := (ship P a b B l r).keys
    u.base.size ≤ l.base.size+r.base.size ∧
    u.mid.size ≤ l.mid.size+r.mid.size+r.base.size ∧
    u.endpts.size ≤ l.endpts.size+r.endpts.size+
      22*(l.base.size+r.base.size+r.mid.size) := by
  have s := shipping_limits P a b B l r
  have v := ship_safe hp a b B l h
  exact ⟨Nat.le_trans v.1.2 s.1,Nat.le_trans v.2.1.2 s.2.1,Nat.le_trans v.2.2.2 s.2.2⟩

theorem Book.blank_ok (P : Int) : blank.Valid P := by
  have h : Inside P empty := fun _ m => (not_mem _ m).elim
  exact ⟨h,h,h⟩

theorem Book.ident (P : Int) (a : Duo) : Covers P a a blank := by
  constructor <;> intros <;> first | omega | contradiction

end Two.Duo
