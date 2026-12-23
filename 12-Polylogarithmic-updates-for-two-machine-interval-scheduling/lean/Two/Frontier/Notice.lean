module
public import Two.Frontier.UpdateSite

@[expose] public section
namespace Two
open Keys Duo Lamp Change

structure Notice where
  cuts : Book
  changed : Keys

namespace Notice

def quiet : Notice := ⟨Book.blank,empty⟩
def meet (P : Int) (l r : Change Face) (x y : Notice) :=
  (ship P l.src.duo r.src.duo r.dst.duo x.cuts y.cuts).keys
def moved (P : Int) (r : Change Face) (x y : Notice) :=
  y.changed.union (transmit P r.src.val x.changed)

structure Sound (P : Int) (l : Change Face) (x : Notice) : Prop where
  start : l.src.Good P
  stop : l.dst.Good P
  first : (l.map Face.duo).Decrease P x.cuts
  last : (l.map Face.val).Lifted P x.changed
  signs : Marks.Spread P (l.map Face.signs)
  book : Book.Spread P (l.map Face.book)
  kw : (l.map Face.kw).Grows P
  active : ∀ z ∈ x.cuts.mid, z ∈ l.dst.signs.fronts
  sent : (l.map Face.sent).Grows P

variable {P : Int} {l r : Change Face} {x y : Notice}

theorem still {a : Face} (h : a.Good P) : Sound P (same a) quiet :=
  ⟨h,h,⟨h.ok.core,h.ok.core,Book.ident ..,Book.blank_ok _⟩,
   ⟨h.ok.residual,h.ok.residual,fun _ m => (not_mem _ m).elim,
     fun _ => Int.le_refl _,fun _ e => (e rfl).elim⟩,
   ⟨.same h.mask.1,.same h.mask.2.1,.same h.mask.2.2⟩,
   ⟨.same h.inside.1.1,.same h.inside.1.2.1,.same h.inside.1.2.2⟩,.same h.inside.2,fun _ m => (not_mem _ m).elim,.same h.insideSent⟩

theorem Sound.meet (hp : 0 < P) (h : Sound P l x) (u : Sound P r y) :
    ((l.zip r Face.product).map Triple.duo).Decrease P (Notice.meet P l r x y) := by
  have v := h.first
  have w := u.first
  have t := (ship_safe hp l.src.duo r.src.duo r.dst.duo x.cuts w.safe).here
  exact ⟨v.start.cat w.start,v.stop.cat w.stop,
    v.cmp.cat hp v.start w.start v.stop w.stop w.cmp
      (shipment hp v.start w.start w.stop t),t.valid⟩

theorem Sound.moved (hp : 0 < P) (h : Sound P l x) (u : Sound P r y) :
    ((l.zip r Face.product).map Triple.mark).Lifted P (Notice.moved P r x y) :=
  h.last.seq hp u.last

theorem moved_bound (P : Int) (r : Change Face) (x y : Notice) :
    (moved P r x y).size ≤ x.changed.size+y.changed.size :=
  Nat.le_trans (card_union ..) (by
    have := transmit_size P r.src.val x.changed; omega)

theorem Sound.bound (hp : 0 < P) (l : Change Face) (x : Notice) (u : Sound P r y) :
    let q := Notice.meet P l r x y
    q.base.size ≤ x.cuts.base.size+y.cuts.base.size ∧
    q.mid.size ≤ x.cuts.mid.size+y.cuts.mid.size+y.cuts.base.size ∧
    q.endpts.size ≤ x.cuts.endpts.size+y.cuts.endpts.size+
      22*(x.cuts.base.size+y.cuts.base.size+y.cuts.mid.size) :=
  shipping_size hp _ _ _ _ u.first.safe

end Notice

namespace Site

def emissions (P : Int) (b : Bool) (l r : Change Face) (x y : Notice) (o : Site)
    (inc : Keys) : Notice :=
  let d := Notice.meet P l r x y
  ⟨d,alarms P b o.base (revised P l.dst r.dst o inc) d (Notice.moved P r x y)⟩

variable {P : Int} {b : Bool} {l r pr : Change Face} {x y w : Notice}
  {o c z : Site} {inc : Keys}

theorem nowGrowing (hp : 0 < P) (h : Notice.Sound P l x) (u : Notice.Sound P r y)
    (p : Good P b o) (fit : Fits P l.src r.src o) (a : Inside P inc)
    (add : ∀ t ∈ (Notice.meet P l r x y).mid, t ∈ inc) :
    Raises P o.base (revised P l.dst r.dst o inc)
      (Notice.meet P l r x y) (Notice.moved P r x y) := by
  have v := h.meet hp u
  have f := h.moved hp u
  have e := shift_motion hp h.first u.first
    (v:=r.map Face.val) (k:=y.changed.size)
    ⟨_,u.last.motion,Nat.le_refl _⟩ h.signs u.signs
  have g := e.up fit.signs
  refine ⟨p.base,revisedOk hp h.stop u.stop p a,?_,?_,g,
    fun _ m => (mem_union ..).mpr (.inl ((mem_union ..).mpr (.inl m))),
    fun _ m => (mem_union ..).mpr (.inl ((mem_union ..).mpr (.inr (add _ m)))),rfl⟩
  · rw [fit.duo]; exact v
  · rw [fit.raw]; exact f

theorem growExposed {t : Lamp} (p : Good P b o) (v : t.Ok P) :
    Marks.Spread P ⟨o.exposed,o.exposed.mix (reveal b t)⟩ := by
  have q := p.view.mask
  have f : o.exposed.Valid P := q
  have g := f.mix (revealValid v b)
  exact ⟨⟨f.1,g.1,fun _ m => (mem_union ..).mpr (.inl m)⟩,
    ⟨f.2.1,g.2.1,fun _ m => (mem_union ..).mpr (.inl m)⟩,
    ⟨f.2.2,g.2.2,fun _ m => (mem_union ..).mpr (.inl m)⟩⟩

theorem newNotice (hp : 0 < P) (h : Notice.Sound P l x) (u : Notice.Sound P r y)
    (v : Notice.Sound P pr w)
    (p : Good P b o) (fit : Fits P l.src r.src o) (wall : Wall P l.src r.src pr.src c o)
    (q : Good P b z) (a : Inside P inc)
    (add : ∀ t ∈ (Notice.meet P l r x y).mid, t ∈ inc) :
    Notice.Sound P ⟨o.face P b,(persist P b l.dst r.dst pr.dst o inc z).face P b⟩
      (emissions P b l r x y o inc) := by
  have t := nowGrowing hp h u p fit a add
  have n := nextGood (pr:=pr.dst) hp h.stop u.stop p q a
  have e := ship_motion hp h.first u.first v.first h.book u.book
  exact ⟨p.view,n.view,t.duo,t.alarms hp _,growExposed p t.stop,e.up wall.data,
    ⟨p.view.inside.2,n.view.inside.2,fun _ m => (mem_union ..).mpr (.inl m)⟩,
    fun z m => (mem_union ..).mpr (.inr ((mem_union ..).mpr (.inr
      ((mem_union ..).mpr (.inl ((mem_union ..).mpr (.inr (add z m)))))))),
    ⟨p.view.insideSent,n.view.insideSent,fun _ m => (mem_union ..).mpr (.inl m)⟩⟩

end Site
end Two
