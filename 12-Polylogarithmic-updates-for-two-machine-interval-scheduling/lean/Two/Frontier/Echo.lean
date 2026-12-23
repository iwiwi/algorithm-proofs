module
public import Two.Frontier.Stationary

@[expose] public section
namespace Two
open Keys Duo Change Agenda Lamp

theorem void_projection (P : Int) (f : Int → Int) : transmit P f empty = empty :=
  by ext; simp [transmit]

theorem void_union : empty.union empty = empty := by ext; simp

theorem Face.void_box (P : Int) (l r s : Face) :
    (l.copy.box P r.copy s).keys = Book.blank := by
  simp only [box,copy,book,Window.null,ship,Shipment.keys,Book.blank,Parcel.mix,
    Parcel.bank,Parcel.image,Parcel.paired,void_projection,void_union]

theorem Site.void_shell (P : Int) (l r : Face) (x : Site) :
    (l.copy.shell P r.copy x.echo.quiet empty).keys = empty := by
  simp only [Face.shell,Face.copy,Window.null,echo,quiet,wire,Lamp.route,
    Parcel.mix,Parcel.bank,Book.blank,Parcel.image,Parcel.loose,cut,pulse,void_projection,void_union]

theorem Site.void_tags (P : Int) :
    (Face.unit.plan P Face.unit).keys.asMarks = Marks.blank := by
  simp only [Face.plan,Face.unit,Marks.blank,placards,Shipment.keys,Book.asMarks,Parcel.mix,
    Parcel.image,Parcel.paired,Parcel.bank,void_projection,void_union]

theorem Site.echo_wall {P : Int} {l r : Face} {x : Site} (hp : 0<P)
    (v : r.Good P) (e : x.mature = false) :
    Site.Wall P l.copy r.copy r x x.echo := by
  have a : r.copy.Good P := ⟨v.ok,v.tags,v.mask,(Window.itself P r.value).valid,fun _ m => (not_mem _ m).elim⟩
  have b := (a.box hp l.copy r).here
  rw [Face.void_box] at b
  refine ⟨b,fun _ h => (not_mem _ h).elim,?_⟩
  have u : x.shadow = empty := by simp [shadow,e]
  rw [u,void_shell]
  exact fun _ => id

theorem Site.echo_station {P : Int} {b : Bool} {l r : Face} {x : Site} (hp : 0<P)
    (v : r.Good P) (e : x.mature = false) (g : x.Good P b) (w : Fits P l r x) :
    Station.Ready P b ⟨l.copy,r.copy,r,x,x.echo⟩ :=
  ⟨g.echo,⟨w.duo,w.raw,w.signs,w.new⟩,echo_wall hp v e⟩

theorem Site.copyCold {P : Int} {b : Bool} {l r : Face} {x : Site} (hp : 0<P)
    (v : r.Good P) (e : x.mature = false) (g : x.Good P b) (w : Fits P l r x)
    (f : x.base.seen = (l.plan P r).keys.asMarks) :
    Station.Account P b ⟨l.copy,r.copy,r,x,x.echo⟩ 0 0 0 0 0 :=
  .empty (echo_station hp v e g w) e rfl rfl f
    ⟨v.ok,v.tags,v.mask,(Window.itself P r.value).valid,fun _ m => (not_mem _ m).elim⟩ hp

theorem Station.Step.shadows {P : Int} {b : Bool} {s t : Station} {q : Toll}
    (hp : 0<P) (z : Step P b s t q) : Grows P ⟨s.site.shadow,t.site.shadow⟩ := by
  have e := z.raised hp
  refine ⟨z.start.own.shadow,z.stop.own.shadow,?_⟩
  have u := e.held.union e.margin
  obtain ⟨_,_,_,f⟩ := z.renew
  have m : t.site.mature = true := by rw [f]; rfl
  simp only [Site.shadow,m,ite_true]
  intro y k
  split at k
  · exact u.2.2 _ k
  exact (not_mem _ k).elim
end Two
