module
public import Two.Frontier.Notice

@[expose] public section
namespace Two
open Keys Duo Change Lamp

/-- Data from one time index and one spatial site. The previous view is
included to make the local accounting independent of the time counter. -/
structure Station where
  left : Face
  right : Face
  prior : Face
  older : Site
  site : Site

namespace Station

def link (P : Int) (s : Station) := s.left.box P s.right s.prior
def tags (P : Int) (s : Station) := s.left.plan P s.right
def road (P : Int) (s : Station) := s.left.shell P s.right s.site.quiet s.older.shadow

def level (s : Station) := s.site.edge.data
def other (s : Station) := s.site.edge.other
def active (s : Station) := s.site.base.onSet
def raw (s : Station) := s.site.base.seen
def marks (s : Station) := s.site.exposed

def anchor (P : Int) (s : Station) := s.site.base.points P
def crossing (P : Int) (s : Station) := s.site.base.credit P
def samples (P : Int) (b : Bool) (s : Station) :=
  s.site.edge.pot P (s.site.face P b).value

def pen (P : Int) (b : Bool) (s : Station) :=
  (s.link P).mass+(s.tags P).mass+(s.road P).mass+s.samples P b+
    200*s.anchor P+8*s.crossing P+200*s.active.size

def size (s : Station) :=
  s.level.weight+s.other.size+s.site.sent.size+s.active.size+s.raw.total+s.marks.total

def reserve (P : Int) (b : Bool) (s : Station) := s.pen P b+s.size

structure Ready (P : Int) (b : Bool) (s : Station) : Prop where
  own : s.site.Good P b
  fits : Site.Fits P s.left s.right s.site
  wall : Site.Wall P s.left s.right s.prior s.older s.site

end Station

structure Toll where
  left : Notice
  right : Notice
  prior : Notice

namespace Toll

def books (q : Toll) := q.left.cuts.weight+q.right.cuts.weight+q.prior.cuts.weight
def moved (q : Toll) := q.left.changed.size+q.right.changed.size
def coin (q : Toll) := q.books+q.moved+1

end Toll

namespace Station
variable {P : Int} {b : Bool} {s t : Station} {q : Toll}

def broken (P : Int) (s t : Station) (q : Toll) :=
  Notice.meet P ⟨s.left,t.left⟩ ⟨s.right,t.right⟩ q.left q.right

def oldLevels (P : Int) (s t : Station) (q : Toll) :=
  Notice.moved P ⟨s.right,t.right⟩ q.left q.right

def events (P : Int) (b : Bool) (s t : Station) (q : Toll) : Notice :=
  ⟨broken P s t q,
    alarms P b s.site.base t.site.base (broken P s t q) (oldLevels P s t q)⟩

def flow (P : Int) (b : Bool) (s t : Station) : Change Triple :=
  ⟨(s.site.face P b).value,(t.site.face P b).value⟩
def windows (s t : Station) : Change Window := ⟨s.site.edge,t.site.edge⟩

def total (P : Int) (b : Bool) (s t : Station) (q : Toll) :=
  t.reserve P b + 100000*q.coin - s.reserve P b

structure Step (P : Int) (b : Bool) (s t : Station) (q : Toll) : Prop where
  start : s.Ready P b
  stop : t.Ready P b
  left : Notice.Sound P ⟨s.left,t.left⟩ q.left
  right : Notice.Sound P ⟨s.right,t.right⟩ q.right
  prior : Notice.Sound P ⟨s.prior,t.prior⟩ q.prior
  shadow : Grows P ⟨s.older.shadow,t.older.shadow⟩
  renew : ∃ a : Keys, Inside P a ∧ (∀ z ∈ (broken P s t q).mid, z ∈ a) ∧
    t.site = Site.persist P b t.left t.right t.prior s.site a t.older
  prev : t.older.Good P b
  beforeThin : Narrow P s.site.base.duo s.site.base.raw
  afterThin : Narrow P t.site.base.duo t.site.base.raw

theorem Step.raised (hp : 0 < P) (z : Step P b s t q) :
    Raises P s.site.base t.site.base (broken P s t q) (oldLevels P s t q) := by
  obtain ⟨_,a,e,h⟩ := z.renew
  rw [h]
  exact Site.nowGrowing hp z.left z.right z.start.own z.start.fits a e

theorem Step.notice (hp : 0 < P) (z : Step P b s t q) :
    Notice.Sound P ⟨s.site.face P b,t.site.face P b⟩ (events P b s t q) := by
  obtain ⟨_,a,e,h⟩ := z.renew
  unfold events broken oldLevels
  rw [h]
  have v := Site.newNotice hp z.left z.right z.prior z.start.own z.start.fits z.start.wall z.prev a e
  simp only [Site.emissions] at v
  simp only [Site.persist] at *
  exact v

theorem Step.fills (z : Step P b s t q) : t.site.base.Full := by
  apply z.stop.own.full
  obtain ⟨_,_,_,e⟩ := z.renew
  rw [e]; rfl

theorem Step.rupture (hp : 0 < P) (z : Step P b s t q) :
    (broken P s t q).weight ≤ 24*q.books := by
  have h := z.right.bound hp ⟨s.left,t.left⟩ q.left
  simp only [broken,Book.weight,Toll.books] at *
  omega

theorem old_bound (P : Int) (s t : Station) (q : Toll) :
    (oldLevels P s t q).size ≤ q.moved := Notice.moved_bound ..

theorem Step.linked (hp : 0 < P) (z : Step P b s t q) :
    Shipment.Transfer P ⟨s.link P,t.link P⟩ (1000*q.books) :=
  ship_motion hp z.left.first z.right.first z.prior.first z.left.book z.right.book

theorem Step.sent (hp : 0 < P) (z : Step P b s t q) :
    Shipment.Transfer P ⟨s.tags P,t.tags P⟩
      (levy q.left.cuts q.right.cuts q.right.changed.size) :=
  shift_motion hp z.left.first z.right.first
    ⟨_,z.right.last.motion,Nat.le_refl _⟩ z.left.signs z.right.signs

theorem Step.road (hp : 0 < P) (z : Step P b s t q) :
    Parcel.Covers P (s.road P) (t.road P) (5*q.right.changed.size+1) :=
  by
    have g := wire_motion (x:=⟨s.site.quiet.base,t.site.quiet.base⟩)
      (i:=⟨s.left.sent,t.left.sent⟩) (j:=⟨s.right.sent,t.right.sent⟩)
      (d:=⟨s.site.edge.data,t.site.edge.data⟩)
      (v:=⟨s.right.val,t.right.val⟩) (k:=q.right.changed.size)
      hp z.left.sent z.right.sent z.shadow (z.notice hp).book ⟨_,z.right.last.motion,Nat.le_refl _⟩
    simp only [Station.road,Face.shell,Site.quiet] at *
    exact g

theorem Step.window (hp : 0 < P) (z : Step P b s t q) :
    Window.Update P (windows s t) (flow P b s t) (broken P s t q) (events P b s t q).changed :=
  let v := z.notice hp
  ⟨v.first,v.last,v.book,v.kw⟩

end Station
end Two
