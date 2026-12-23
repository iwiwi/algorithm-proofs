module
public import Two.Frontier.BridgeRead

@[expose] public section
namespace Two
open Keys Duo Machine Cell Change

/-- One temporal view, with two ordinary projections and the local marked scalar. -/
structure Triple where
  duo : Duo
  mark : Int → Int

structure Window where
  data : Book
  other : Keys

namespace Triple

def unit : Triple := ⟨⟨id,id⟩,id⟩

def ofLamp (P : Int) (b : Bool) (x : Lamp) : Triple := ⟨x.duo,x.light P b⟩

def followed (a b : Triple) : Triple :=
  ⟨a.duo.cat b.duo,fun x => b.mark (a.mark x)⟩

structure Ok (P : Int) (a : Triple) : Prop where
  core : a.duo.Ok P
  residual : Circle P a.mark
  above : ∀ x, a.duo.f x ≤ a.mark x
  front : ∀ x, a.duo.d x ≤ x
  marked : ∀ x, a.mark x ≤ x

def Range (B : Int) (a : Triple) := ∀ x, x-B ≤ a.duo.f x

variable {P B C : Int} {a b : Triple}

theorem neutral (P : Int) : Ok P unit :=
  ⟨⟨Circle.id _,Circle.id _,fun _ => Int.le_refl _,fun h => Int.le_of_lt h⟩,
    Circle.id _,fun _ => Int.le_refl _,fun _ => Int.le_refl _,fun _ => Int.le_refl _⟩

theorem emptyRange (h : 0 ≤ B) : Range B unit := fun _ => by simp only [unit,id]; omega

theorem Ok.low (v : a.Ok P) (x : Int) : a.duo.f x ≤ x :=
  Int.le_trans (v.core.le _) (v.front _)

theorem Ok.product (u : a.Ok P) (v : b.Ok P) : (a.followed b).Ok P where
  core := u.core.cat v.core
  residual := u.residual.cat v.residual
  above x := Int.le_trans (v.core.base.mono (u.above x)) (v.above _)
  front _ := Int.max_le.mpr ⟨Int.le_trans (v.low _) (u.front _),
    Int.le_trans (v.front _) (u.low _)⟩
  marked _ := Int.le_trans (v.marked _) (u.marked _)

theorem Range.product (u : a.Range B) (v : b.Range C) : (a.followed b).Range (B+C) := by
  intro x
  have := u x
  have := v (a.duo.f x)
  change _ ≤ b.duo.f (a.duo.f x)
  omega

theorem mark_ok {x : Lamp} (hp : 0 < P) (v : x.Ok P)
    (h : ∀ z, x.duo.d z ≤ z) (t : ∀ z, x.raw z ≤ z) (b : Bool) :
    (ofLamp P b x).Ok P := by
  refine ⟨v.jobs,v.light hp _,v.above hp _,h,?_⟩
  cases b with
  | false => exact t
  | true =>
    intro z
    let y := clamp P x.duo.f x.cap z
    have s : y ≤ z := (clamp_lift hp v.jobs.base _).down _
    exact Int.max_le.mpr ⟨Int.le_trans (t y) s,
      Int.le_trans (v.jobs.mode_le (s:=x.onSet) y).2 (Int.le_trans (h y) s)⟩

end Triple

namespace Window

def null : Window := ⟨Book.blank,empty⟩

def Valid (P : Int) (d : Window) := d.data.Valid P ∧ Inside P d.other

structure Links (P : Int) (x y : Triple) (d : Window) : Prop where
  valid : d.Valid P
  ordinary : Covers P x.duo y.duo d.data
  extra : Release P d.other x.mark y.mark

def moves (P : Int) (d : Window) (x : Triple) :=
  pair (sheet P d.data.base (adj P x.duo.f)) (pair (sheet P d.data.all (adj P x.duo.d))
    (sheet P d.other (adj P x.mark)))

def result (x : Triple) (z : Int) :=
  pair (num (x.duo.f z)) (pair (num (x.duo.d z)) (num (x.mark z)))

def pot (P : Int) (d : Window) (x : Triple) :=
  (transmit P (adj P x.duo.f) d.data.base).size +
  (Parcel.paired P (adj P x.duo.f) (adj P x.duo.d) d.data.all).mass +
  (transmit P (adj P x.mark) d.other).size

variable {P : Int} {x y : Triple} {d : Window}

theorem itself (P : Int) (x : Triple) : Links P x x null :=
  ⟨⟨Book.blank_ok _,fun _ h => (not_mem _ h).elim⟩,Book.ident ..,
    ⟨fun _ => Int.le_refl _,fun _ h => (h rfl).elim⟩⟩

theorem Links.first (hp : 0 < P) (u : x.Ok P) (h : Links P x y d) :
    overlay P y.duo.f d.data.base (adj P x.duo.f) = x.duo.f :=
  overlay_eq hp u.core.base h.valid.1.1 h.ordinary.lo h.ordinary.fast.whereAt

theorem Links.high (hp : 0 < P) (u : x.Ok P) (v : y.Ok P) (h : Links P x y d) :
    overlay P (fallback P x.duo y.duo d.data) d.data.all (adj P x.duo.d) = x.duo.d :=
  h.ordinary.restore hp u.core v.core h.valid.1.all

theorem Links.mark (hp : 0 < P) (u : x.Ok P) (h : Links P x y d) :
    overlay P y.mark d.other (adj P x.mark) = x.mark :=
  overlay_eq hp u.residual h.valid.2 h.extra.le h.extra.whereAt

theorem pot_le (P : Int) (d : Window) (x : Triple) :
    d.pot P x ≤ 12*d.data.weight+d.other.size := by
  unfold pot
  have := d.data.all_le
  have := transmit_size P (adj P x.duo.f) d.data.base
  have := transmit_size P (adj P x.mark) d.other
  have := Parcel.paired_bound P (adj P x.duo.f) (adj P x.duo.d) d.data.all
  unfold Book.weight at *
  omega

end Window
end Two
