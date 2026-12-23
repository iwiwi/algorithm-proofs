module
public import Two.Frontier.RelayJob

@[expose] public section
namespace Two.Transition
open Keys Duo Change Agenda

variable {P : Int} {b : Bool} {H h j i a n : Nat} {d e : Agenda} {t : Transition}

theorem fitShape {l r : Face} {x : Site} (hp : 0 < P) (fit : Site.Fits P l r x)
    (u : l.Good P) (v : r.Good P) (i : Settled P l.duo l.val) (j : Settled P r.duo r.val) :
    Narrow P x.base.duo x.base.raw := by
  rw [fit.duo,fit.raw]
  exact Settled.cat (u:=l.val) (v:=r.val) hp u.ok.core v.ok.core u.ok.residual v.ok.residual u.tags.above
    v.tags.above i j

theorem drop_small {l r : Change Face} {x y : Notice} {w m : Nat}
    (p : Large H) (g : 0 < P) (f : h+1 ≤ H) (z : w+m ≤ n)
    (i : Notice.Sound P l x) (j : Notice.Sound P r y)
    (v : x.Narrow H h w) (u : y.Narrow H h m) :
    (Notice.meet P l r x y).Valid P ∧ (Notice.meet P l r x y).mid.size ≤ n*H := by
  have q := v.up g p (Nat.le_trans (Nat.le_succ _) f) j u z l empty
  have m := Nat.mul_le_mul_right n f
  rw [Nat.mul_comm H n] at m
  exact ⟨(i.meet g j).safe,Nat.le_trans q.two m⟩

theorem Prepared.erase (v : t.Prepared P b H h j d e a n) (u : i ≤ t.keep) :
    (t.erasure P i).Valid P ∧ (t.erasure P i).mid.size ≤ a := by
  obtain ⟨_,_,_,_,_,eq,x,y⟩ := v.events
  unfold erasure
  have d := drop_small v.old.large v.old.pos v.old.len eq
    (x.sound _ u) (y.sound _ u) (x.small _ u) (y.small _ u)
  exact ⟨d.1,Nat.le_trans d.2 v.reserved⟩

theorem Prepared.cover (v : t.Prepared P b H h j d e a n) (s : 1 ≤ i) (u : i ≤ t.keep+1) :
    Inside P (t.mid P i) := by
  have h := v.right.ok i (Nat.le_trans u (Nat.le_of_eq v.next.len.symm))
  have q := (h.box v.old.pos (t.newL.face i) (t.newR.face (i-1)))
  rw [mid]
  split
  next m =>
    have a := (v.old.state.ready i s (Nat.le_trans m v.next.stop)).own.view.inside.1
    exact (q.put a).valid.1.union (q.put a).valid.2.1
  exact q.here.valid.1.union q.here.valid.2.1

theorem Prepared.relay (v : t.Prepared P b H h j d e a n) (s : 1 ≤ i) (u : i ≤ t.keep) :
    Inside P (t.inc P b i) :=
  Relay.inside (t.signals P b) (fun _ _ e => (v.erase e).1.2.1)
    (fun _ a c => v.cover a c) (Lamp.pulse_ok v.old.pos _ _) s u

theorem Prepared.step (v : t.Prepared P b H h j d e a n)
    (s : 1 ≤ i) (u : i ≤ t.keep) :
    Station.Step P b (t.before i) (t.after P b i) (t.toll i) := by
  obtain ⟨_,_,_,_,_,_,x,y⟩ := v.events
  have hp := v.old.pos
  induction i with
  | zero => contradiction
  | succ i ih =>
    have first := v.old.state.ready _ s (Nat.le_trans u v.next.stop)
    have last : (t.sites P b i).Good P b ∧
        Grows P ⟨(t.prior.site i).shadow,(t.sites P b i).shadow⟩ := by
      by_cases e : i=0
      · rw [e,start,v.old.state.unit]
        exact ⟨Site.initial hp b,.same (Site.initial hp b).shadow⟩
      have r := ih (by omega) (by omega)
      exact ⟨r.stop.own,r.shadows hp⟩
    have d₀ := x.sound _ u
    have d₁ := y.sound _ u
    have d₂ := y.sound i (by omega)
    have a := v.relay s u
    refine ⟨first,?_,d₀,d₁,d₂,last.2,⟨t.inc P b (i+1),a,
      fun _ m => Relay.self (t.signals P b) s u m,stay P b s u⟩,last.1,?_,?_⟩
    · simp only [after,stay P b s u,renew,Nat.add_sub_cancel]
      exact ⟨Site.nextGood hp d₀.stop d₁.stop first.own last.1 a,
        Site.nextFits hp d₁.stop first.own,(Site.nextWall hp d₁.stop first.own last.1).wall⟩
    · have d := Nat.le_trans u v.next.stop
      exact fitShape hp first.fits d₀.start d₁.start (v.old.left.settled _ d)
        (v.old.right.settled _ d)
    · have e₁ := v.next.len
      have k : i+1 ≤ e.len := by omega
      simp only [after,stay P b s u,renew,Nat.add_sub_cancel]
      exact fitShape hp (Site.nextFits hp d₁.stop first.own) d₀.stop d₁.stop
        (v.left.settled _ k) (v.right.settled _ k)

theorem Prepared.older (v : t.Prepared P b H h j d e a n) (u : i ≤ t.keep) :
    (t.sites P b i).Good P b ∧
    Site.Fits P (t.newL.face i) (t.newR.face i) (t.sites P b i) ∧
    (t.sites P b i).base.cap = none ∧
    (t.sites P b i).shadow = (t.sites P b i).base.backstop := by
  by_cases h : i=0
  · rw [h,start,v.left.unit,v.right.unit]
    exact ⟨Site.initial v.old.pos b,Site.unit_fit P,rfl,Site.unit_shadow⟩
  have p := v.step (by omega) u
  have e := mature P b (by omega) u
  exact ⟨p.stop.own,p.stop.fits,(p.stop.own.hot e).1,by rw [Site.shadow,ite_eq_left e]⟩

theorem Prepared.all (v : t.Prepared P b H h j d e a n) (w : t.finalMarks P b)
    (s : 1 ≤ i) (u : i ≤ t.keep+1) :
    (t.after P b i).Ready P b ∧
    Site.FullWall P (t.newL.face i) (t.newR.face i) (t.newR.face (i-1))
      (t.sites P b (i-1)) (t.sites P b i) := by
  have hp := v.old.pos
  have e₀ := v.next.len
  have l := v.left.ok i (by omega)
  have r := v.right.ok i (by omega)
  by_cases z : i ≤ t.keep
  · have q := v.step s z
    exact ⟨q.stop,by rw [stay P b s z,renew]; exact Site.nextWall hp r q.start.own q.prev⟩
  have g := (v.older (Nat.le_refl _)).1
  rw [show i = t.keep+1 by omega] at l r ⊢
  have l₀ := v.left.tiny
  have r₀ := v.right.tiny
  unfold Ribbon.last at l₀ r₀
  rw [e₀] at l₀ r₀
  simp only [after,build,Nat.add_sub_cancel,born]
  exact ⟨⟨Site.begun hp l r g l₀ r₀ w,Site.beginFits hp r,(Site.beginWall hp r g).wall⟩,
    Site.beginWall hp r g⟩

theorem Prepared.subset (v : t.Prepared P b H h j d e a n)
    (s : 1 ≤ i) (u : i ≤ t.keep) (z : Int) (m : z ∈ t.prior.mids i) :
    z ∈ t.mid P i := by
  rw [←whereAt P b s (by omega : i ≤ t.keep+1)]
  have h := (v.step s u |>.notice v.old.pos).book
  exact (mem_union ..).mpr (((mem_union ..).mp m).imp (h.1.2.2 _) (h.2.1.2.2 _))

end Two.Transition
