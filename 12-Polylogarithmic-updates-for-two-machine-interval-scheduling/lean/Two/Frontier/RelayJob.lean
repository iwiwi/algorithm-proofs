module
public import Two.Frontier.Echo

@[expose] public section
namespace Two
open Keys Duo Change Agenda

/-- Data supplied at one node. The predecessor at 0 is always the unit. -/
structure Transition where
  left : Ribbon
  right : Ribbon
  prior : Deck
  newL : Ribbon
  newR : Ribbon
  dx : Nat → Notice
  dy : Nat → Notice
  keep : Nat
  point : Signal

namespace Transition

def before (t : Transition) (i : Nat) := t.prior.atRank t.left t.right i
def toll (t : Transition) (i : Nat) : Toll := ⟨t.dx i,t.dy i,t.dy (i-1)⟩
def erasure (P : Int) (t : Transition) (i : Nat) :=
  Notice.meet P ⟨t.left.face i,t.newL.face i⟩ ⟨t.right.face i,t.newR.face i⟩ (t.dx i) (t.dy i)
def born (P : Int) (b : Bool) (t : Transition) (z : Site) :=
  Site.beginSite P b (t.newL.face (t.keep+1)) (t.newR.face (t.keep+1))
    (t.newR.face t.keep) t.point z

def mid (P : Int) (t : Transition) (i : Nat) :=
  if i ≤ t.keep then
    (Site.nextCore P (t.newL.face i) (t.newR.face i) (t.newR.face (i-1)) (t.prior.site i)).watched
  else ((t.newL.face i).box P (t.newR.face i) (t.newR.face (i-1))).keys.watched

def signals (P : Int) (b : Bool) (t : Transition) : Relay.Signals :=
  ⟨t.keep,fun i => (t.erasure P i).mid,t.prior.mids,t.mid P,
    (t.born P b Site.unit).base.onSet⟩

def inc (P : Int) (b : Bool) (t : Transition) (i : Nat) := (t.signals P b).gather i

def renew (P : Int) (b : Bool) (t : Transition) (i : Nat) (z : Site) :=
  Site.persist P b (t.newL.face i) (t.newR.face i) (t.newR.face (i-1))
    (t.prior.site i) (t.inc P b i) z

def rise (P : Int) (b : Bool) (t : Transition) : Nat → Site
  | 0 => Site.unit
  | i+1 => t.renew P b (i+1) (rise P b t i)

def sites (P : Int) (b : Bool) (t : Transition) (i : Nat) :=
  if i ≤ t.keep then t.rise P b i else t.born P b (t.rise P b t.keep)

def after (P : Int) (b : Bool) (t : Transition) (i : Nat) : Station :=
  ⟨t.newL.face i,t.newR.face i,t.newR.face (i-1),t.sites P b (i-1),t.sites P b i⟩

def notes (P : Int) (b : Bool) (t : Transition) (i : Nat) :=
  if i=0 then Notice.quiet
  else Station.events P b (t.before i) (t.after P b i) (t.toll i)

def fee (P : Int) (b : Bool) (t : Transition) (i : Nat) :=
  Station.total P b (t.before i) (t.after P b i) (t.toll i)

def volume (d : Agenda) (a : Nat) (t : Transition) := d.arrive t.prior.width t.keep a
def width (d : Agenda) (a : Nat) (t : Transition) := d.renew t.prior.width t.keep a

def update (P : Int) (b : Bool) (d : Agenda) (a : Nat) (t : Transition) : Deck :=
  ⟨t.sites P b,t.width d a,
    fun i => if i ≤ t.keep then t.prior.alarm i+(t.notes P b i).changed.size else 0,
    fun i => t.newL.quota i+t.newR.quota i+((t.after P b i).outside P).size⟩

def skip (d : Agenda) (a : Nat) (t : Transition) : Deck :=
  ⟨fun i => if i ≤ t.keep then t.prior.site i else (t.prior.site t.keep).echo,
   t.width d a,fun i => if i ≤ t.keep then t.prior.alarm i else 0,
   fun i => if i ≤ t.keep then t.prior.quota i else 0⟩

def send (P : Int) (b : Bool) (d : Agenda) (a : Nat) (t : Transition) :=
  if t.volume d a = 0 then t.skip d a else t.update P b d a

def flash (P : Int) (b : Bool) (d : Agenda) (a : Nat) (t : Transition) :=
  if t.volume d a = 0 then fun _ => Notice.quiet else t.notes P b

def bill (P : Int) (b : Bool) (H j : Nat) (d : Agenda) (a : Nat) (t : Transition) :=
  d.payment H j t.prior.width t.keep a (t.fee P b)

def finalMarks (P : Int) (b : Bool) (t : Transition) :=
  let x := (t.born P b Site.unit).base
  Tags P x.duo (x.light P b) (marksFor P x.duo.f (x.light P b) t.point)

/-- The two children have already been updated. Parameters a, n count real
touches and the number of actual edits below the current spatial node. -/
structure Prepared (P : Int) (b : Bool) (H h j : Nat) (d e : Agenda) (a n : Nat)
    (t : Transition) : Prop where
  old : t.prior.Local P b H h j d t.left t.right
  next : Next H d e t.keep
  bound : n ≤ 1
  edits : n ≤ a
  reserved : n * H ≤ a
  left : t.newL.Valid P H h j e
  right : t.newR.Valid P H h j e
  events : ∃ u v i k, u+v ≤ a ∧ i+k ≤ n ∧
    t.left.Alter P H h d t.keep u i t.newL t.dx ∧
    t.right.Alter P H h d t.keep v k t.newR t.dy
  stable : a=0 → 0<t.volume d a →
    (t.signals P b).fresh = (t.prior.site d.len).base.onSet

variable {P : Int} {b : Bool} {H h j i a n : Nat} {d e : Agenda} {t : Transition}

theorem start (P : Int) (b : Bool) (t : Transition) : t.sites P b 0 = Site.unit := by
  rw [sites,ite_eq_left (Nat.zero_le _),rise]

theorem build (P : Int) (b : Bool) (t : Transition) :
    t.sites P b (t.keep+1) = t.born P b (t.sites P b t.keep) := by
  rw [sites,ite_eq_right (by omega),sites,ite_eq_left (Nat.le_refl _)]

theorem stay (P : Int) (b : Bool) (s : 1 ≤ i) (u : i ≤ t.keep) :
    t.sites P b i = t.renew P b i (t.sites P b (i-1)) := by
  cases i with
  | zero => contradiction
  | succ i =>
    rw [sites,ite_eq_left u,rise,sites,ite_eq_left (by omega),Nat.add_sub_cancel]

theorem mature (P : Int) (b : Bool) (s : 1 ≤ i) (u : i ≤ t.keep) :
    (t.sites P b i).mature = true := by rw [stay P b s u]; rfl

theorem whereAt (P : Int) (b : Bool) (s : 1 ≤ i) (u : i ≤ t.keep+1) :
    (t.sites P b i).edge.data.watched = t.mid P i := by
  by_cases e : i ≤ t.keep
  · rw [stay P b s e,mid,ite_eq_left e]; rfl
  rw [show i = t.keep+1 by omega,build,mid,ite_eq_right (by omega),Nat.add_sub_cancel]
  rfl

theorem Prepared.split (v : t.Prepared P b H h j d e a n) (s : 1 ≤ i) (u : i ≤ e.len) :
    t.newL.width i+t.newR.width i ≤ t.width d a i := by
  obtain ⟨p,q,_,_,l,_,x,y⟩ := v.events
  rw [x.width,y.width,width]
  by_cases r : i ≤ t.keep
  · rw [renew_at _ _ _ r,renew_at _ _ _ r,renew_at _ _ _ r]
    exact v.old.state.charge i s (Nat.le_trans r v.next.stop)
  have c := v.next.len
  rw [show i = t.keep+1 by omega,renew_end,renew_end,renew_end]
  have := (Agenda.Valid.split v.old.state.charge t.keep).1
  unfold arrive; omega

theorem Prepared.tollAt (v : t.Prepared P b H h j d e a n) (u : i ≤ t.keep) :
    (t.toll i).books ≤ 3*amp H 4 1 (t.volume d a) := by
  obtain ⟨_,_,w,r,_,m,x,y⟩ := v.events
  have := v.bound
  have g := v.old.large
  have k := Nat.le_trans (Nat.le_succ _) v.old.len
  have f := (x.small _ u).small g k
  have z := (y.small _ u).small g k
  have p := (y.small (i-1) (by omega)).small g k
  have := amp_mono H 4 2 (show w ≤ n by omega)
  have := amp_mono H 4 2 (show r ≤ n by omega)
  have o := amp_mono H 4 1 v.reserved
  rw [Nat.mul_comm n H,←amp_scale,←amp_more] at o
  have := amp_mono H 4 1 (show a ≤ t.volume d a from Nat.le_add_left ..)
  simp only [Toll.books,toll,Nat.reduceAdd] at *
  omega

end Transition
end Two
