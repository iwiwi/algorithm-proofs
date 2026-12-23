module
public import Two.Frontier.Saturation

@[expose] public section
namespace Two
open Keys Duo Change Agenda

theorem Station.Account.born {P : Int} {b : Bool} {s : Station} {p : Signal}
    (hp : 0 < P) (h : s.Ready P b) (v : s.right.Good P)
    (e : s.site = Site.beginSite P b s.left s.right s.prior p s.older) :
    s.Account P b 0 0 0 0 0 := by
  have f : s.site.mature = false := by rw [e]; rfl
  have y : s.level = (s.link P).keys := by rw [Station.level,e]; rfl
  have r : s.raw = (s.tags P).keys.asMarks := by rw [Station.raw,e]; rfl
  apply Station.Account.cold h f y r v _ hp
  rw [Station.other,Station.road,e]
  exact Lamp.wire_size ..

namespace Transition
variable {P : Int} {b : Bool} {H h j i a n : Nat} {d e : Agenda} {t : Transition}

theorem Prepared.hot (v : t.Prepared P b H h j d e a n) (p : 0<t.volume d a) (u : i ≤ t.keep) :
    1 ≤ e.after (t.width d a) i := by
  rw [width,v.next.added _ _ u]
  exact Nat.le_trans p (Nat.add_le_add_right (d.narrows t.prior.width u) _)

theorem Prepared.funded (v : t.Prepared P b H h j d e a n) (w : t.finalMarks P b)
    (p : 0<t.volume d a) (s : 1 ≤ i) (u : i ≤ e.len) :
    (t.after P b i).Account P b (Deck.exposure e (t.width d a) H i) (amp H 5 0 (e.after (t.width d a) i))
      (t.newL.alarm i) (t.newR.alarm i) ((t.update P b d a).alarm i) := by
  have c := v.next.len
  by_cases z : i ≤ t.keep
  · have y := v.old.state.book i s (Nat.le_trans z v.next.stop)
    obtain ⟨_,_,w₀,w₁,_,bound,l,r⟩ := v.events
    have k : d.age t.prior.width i+1 ≤ e.age (t.width d a) i :=
      Nat.le_trans (Nat.add_le_add_left p _) (v.next.increase _ _ z)
    have g : Deck.exposure d t.prior.width H i + 100000*((t.toll i).books+1) ≤
        Deck.exposure e (t.width d a) H i := by
      have f := Nat.le_trans (Nat.le_succ _) v.old.len
      have u := v.old.large
      have := (l.small _ z).small u f
      have := (r.small _ z).small u f
      have := (r.small (i-1) (by omega)).small u f
      have := amp_mono H 4 2 (show w₀ ≤ n by omega)
      have := amp_mono H 4 2 (show w₁ ≤ n by omega)
      have q := amp_mono H 4 0 k
      rw [amp_add] at q
      have g := amp_mono H 4 1 (show d.after t.prior.width i+H*n ≤ e.after (t.width d a) i by
        rw [width,v.next.added _ _ z,Nat.mul_comm H n]
        exact Nat.add_le_add_left v.reserved _)
      rw [amp_add,←amp_scale,←amp_more] at g
      have := u.minAmp 4 0 1
      unfold Deck.exposure
      simp only [Toll.books,toll,Nat.reduceAdd] at *
      omega
    have cheap : amp H 5 0 (d.after t.prior.width i) + Station.Toll.firstPrice (t.toll i) ≤
        amp H 5 0 (e.after (t.width d a) i) := by
      have w := amp_mono H 5 0 (show d.after t.prior.width i+n ≤ e.after (t.width d a) i by
        rw [width,v.next.added _ _ z]
        exact Nat.add_le_add_left v.edits _)
      rw [amp_add] at w
      have y : 3000*n ≤ amp H 5 0 n := by simp only [amp,Nat.pow_zero,Nat.mul_one]; omega
      have := (l.small _ z).one
      have := (r.small _ z).one
      have := (r.small (i-1) (by omega)).one
      have := v.bound
      simp only [Station.Toll.firstPrice,toll]
      omega
    simp only [update,ite_eq_left z,notes,ite_eq_right (show i≠0 by omega)]
    exact y.more v.old.pos (v.step s z) g cheap (l.emit i s z) (r.emit i s z)
  have x : i=t.keep+1 := by omega
  have h₀ : i=e.len := by omega
  have h₁ (r : Ribbon) : r.atAge e i=0 := by rw [Ribbon.atAge,h₀,endTail]
  have g := (v.all w s (by omega : i ≤ t.keep+1)).1
  rw [v.left.rest s u (h₁ _),v.right.rest s u (h₁ _),
    Deck.exposure,show e.age (t.width d a) i=0 by rw [h₀,gone],
    show e.after (t.width d a) i=0 by rw [h₀,endTail]]
  simp only [update,ite_eq_right z,amp,Nat.mul_zero,Nat.add_zero]
  refine Station.Account.born (p:=t.point) v.old.pos g (v.right.ok i u) ?_
  simp only [x,after,build,Nat.add_sub_cancel,born]

theorem Prepared.plain (v : t.Prepared P b H h j d e a n) (w : t.finalMarks P b)
    (s : 1 ≤ i) (u : i ≤ e.len) :
    Station.Plain P H (e.after (t.width d a) i / H) (t.after P b i) := by
  have c := v.next.len
  by_cases z : i ≤ t.keep
  · have y := v.old.state.plain i s (Nat.le_trans z v.next.stop)
    have r := (v.step s z).bookLimit v.old.pos
    have g : Station.Toll.firstPrice (t.toll i) ≤ amp H 5 0 n ∧
        1000*(t.toll i).books ≤ amp H 5 2 n := by
      obtain ⟨_,_,m,l,_,b,x,j⟩ := v.events
      have p := v.old.large
      have f := Nat.le_trans (Nat.le_succ _) v.old.len
      have := (x.small _ z).one
      have := (j.small _ z).one
      have := (j.small (i-1) (by omega)).one
      have := (x.small _ z).small p f
      have := (j.small _ z).small p f
      have := (j.small (i-1) (by omega)).small p f
      have := amp_mono H 4 2 (show m ≤ n by omega)
      have := amp_mono H 4 2 (show l ≤ n by omega)
      have := p.boost 4 2 n
      have := p.boost 4 0 n
      have := p.minAmp 4 0 n
      simp only [Station.Toll.firstPrice,Toll.books,toll,Nat.reduceAdd] at *
      omega
    rw [width,v.next.added _ _ z]
    change Station.Plain _ _ _ _ at y
    have e₁ := y.base
    have e₂ := y.middle
    have e₃ := y.extra
    simp only [before] at r
    have z : d.after t.prior.width i / H + n ≤ (d.after t.prior.width i+a)/H := by
      apply (Nat.le_div_iff_mul_le v.old.large.pos).mpr
      rw [Nat.add_mul]
      exact Nat.add_le_add (Nat.div_mul_le_self ..) v.reserved
    have e₄ := amp_mono H 5 0 z
    have e₅ := amp_mono H 5 2 z
    rw [amp_add] at e₄ e₅
    constructor <;> omega
  have g := (v.all w s (by omega : i ≤ t.keep+1)).1
  have z₀ : i=t.keep+1 := by omega
  rw [Agenda.after,show i=e.len by omega,portion_self,Nat.zero_div,show e.len=i by omega]
  apply Station.Account.none (Station.Account.born (p:=t.point) v.old.pos g (v.right.ok i u) ?_)
  simp only [z₀,after,build,Nat.add_sub_cancel,born]

theorem Prepared.miss (v : t.Prepared P b H h j d e a n)
    (s : 1 < i) (u : i ≤ t.keep) :
    (t.update P b d a).quota i+(((t.prior.site i).face P b).misses (t.notes P b i)).size ≤
      t.prior.quota i+n := by
  obtain ⟨_,_,_,_,_,h,x,y⟩ := v.events
  have l := x.miss i s u
  have r := y.miss i s u
  have g := (v.old.state.reserve _ s (Nat.le_trans u v.next.stop)).1
  have f := (v.step (by omega) u).loss
  simp only [update,notes,ite_eq_right (by omega : ¬i=0),before,Deck.atRank,toll] at f g ⊢
  omega

theorem Prepared.newReserve (v : t.Prepared P b H h j d e a n) :
    H*(t.newL.quota (t.keep+1)+t.newR.quota (t.keep+1)) ≤ t.volume d a := by
  have g := v.next.len
  have w := v.next.start
  have l := (v.left.reserve (t.keep+1) (by omega) (by omega)).2
  have r := (v.right.reserve (t.keep+1) (by omega) (by omega)).2
  have f := v.split (i:=t.keep+1) (by omega) (by omega)
  rw [width,renew_end] at f
  rw [Agenda.after,g,portion_self,Nat.add_zero] at l r
  rw [Nat.mul_add]
  exact Nat.le_trans (Nat.add_le_add l r) f

theorem Prepared.reserve (v : t.Prepared P b H h j d e a n)
    (s : 1 < i) (u : i ≤ e.len) :
    H*(t.update P b d a).quota i ≤ t.width d a i+e.after (t.width d a) i := by
  by_cases c : i ≤ t.keep
  · have f := Nat.mul_le_mul_left H (Nat.le_trans (Nat.le_add_right ..) (v.miss s c))
    have g := (v.old.state.reserve _ s (Nat.le_trans c v.next.stop)).2
    have h := v.reserved
    rw [Nat.mul_add,Nat.mul_comm H n] at f
    rw [width,v.next.added _ _ c,renew_at _ _ _ c]
    omega
  have g := v.next.len
  have y : (t.after P b (t.keep+1)).level = ((t.after P b (t.keep+1)).link P).keys := by
    rw [Station.level,after,build]; rfl
  have z : ((t.after P b (t.keep+1)).outside P).size ≤ 0 := by
    rw [Station.outside,y]
    apply card_mono (t:=Keys.empty)
    intro x a
    obtain ⟨a,b⟩ := (mem_diff ..).mp a
    exact (b a).elim
  rw [show i=t.keep+1 by omega,width,renew_end,update]
  simp only [Nat.eq_zero_of_le_zero z,Nat.add_zero]
  exact Nat.le_trans v.newReserve (Nat.le_add_right ..)

theorem Prepared.sound (v : t.Prepared P b H h j d e a n) (u : i ≤ t.keep) :
    Notice.Sound P ⟨(t.prior.site i).face P b,(t.sites P b i).face P b⟩ (t.notes P b i) := by
  by_cases q : i=0
  · simp only [q,v.old.state.unit,start,notes,ite_true,Site.unit_face]
    exact Notice.still (Face.pure _)
  rw [notes,ite_eq_right q]
  exact (v.step (by omega) u).notice v.old.pos

theorem Prepared.stale (v : t.Prepared P b H h j d e a n) (s : 1 ≤ i) (u : i ≤ e.len) :
    (Witness.waste P ((t.sites P b i).base.light P b)
      ((t.sites P b (i-1)).base.light P b) (t.sites P b i).sent).size ≤ (t.update P b d a).alarm i := by
  have len := v.next.len
  by_cases z : i ≤ t.keep
  · have k := Nat.le_trans z v.next.stop
    have l := v.sound (i:=i-1) (b:=b) (by omega)
    have y := v.sound (b:=b) z
    have h := Witness.charge v.old.pos (u:=(t.prior.site i).sent)
      (v.old.state.good v.old.pos k).view.insideSent y.last
      l.last.stop l.last.moves.le (t.sites P b i).edge.other
    have eq : (t.sites P b i).sent = Witness.includeNew P
        ((t.sites P b i).base.light P b) ((t.sites P b (i-1)).base.light P b)
        (t.prior.site i).sent (t.sites P b i).edge.other := by rw [stay P b s z]; rfl
    simp only [eq,update,ite_eq_left z]
    exact Nat.le_trans h (Nat.add_le_add_right (v.old.state.stale i s k) _)
  simp only [show i=t.keep+1 by omega,build,update,Nat.add_sub_cancel,
    ite_eq_right (by omega : ¬t.keep+1≤t.keep)]
  exact Nat.le_of_eq (Witness.clean P _ _ _)

theorem Prepared.run (v : t.Prepared P b H h j d e a n) (w : t.finalMarks P b)
    (p : 0<t.volume d a) :
    (t.update P b d a).State P b H e t.newL t.newR := by
  have f := v.next.len
  refine ⟨start P b t,fun _ => v.split,fun _ s u => (v.all w s (by omega)).1,
    fun _ s u => v.peer w s (by omega),fun _ s u => (v.active (b:=b) s (by omega)).1,
    fun _ s u => (v.active (b:=b) s (by omega)).2,fun _ => v.activeCost p,
    fun _ => v.funded w p,?_,?_,fun _ => v.plain w,fun _ s u => ⟨Nat.le_refl _,v.reserve s u⟩,fun _ => v.stale⟩
  · intro i s u q
    have r : t.keep < i := Nat.lt_of_not_ge (fun z =>
      Nat.not_lt_of_le (v.hot p z) (Nat.lt_one_iff.mpr q))
    simp only [update,show i=t.keep+1 by omega,build,ite_eq_right (by omega : ¬ t.keep+1≤t.keep)]
    exact ⟨rfl,True.intro,rfl⟩
  · intro i s u q
    have g : (t.width d a) i+e.after (t.width d a) i=0 := by
      have := e.width_le (t.width d a) i
      change e.span (t.width d a) i=0 at q
      unfold span at *
      omega
    by_cases r : i≤t.keep
    · have := v.hot p r; omega
    rw [show i=t.keep+1 by omega,width,renew_end] at g
    unfold volume at p
    omega

theorem Prepared.alter (v : t.Prepared P b H h j d e a n)
    (p : 0<t.volume d a) :
    (t.prior.ribbon P b).Alter P H (h+1) d t.keep a n
      ((t.update P b d a).ribbon P b) (t.notes P b) := by
  refine ⟨rfl,?_,?_,?_,fun e => False.elim (Nat.ne_of_gt p e),fun _ => v.miss⟩
  · exact fun _ u => v.sound u
  · intro i u
    by_cases q : i=0
    · rw [notes,ite_eq_left q]
      exact Notice.calm ..
    obtain ⟨_,_,_,_,_,e,x,y⟩ := v.events
    rw [notes,ite_eq_right q]
    exact (x.small _ u).up v.old.pos v.old.large (Nat.le_trans (Nat.le_succ _) v.old.len)
      (y.sound _ u) (y.small _ u) e ⟨t.left.face i,t.newL.face i⟩ _
  · intro i _ u
    simp only [Deck.ribbon,update,ite_eq_left u]
    exact Nat.le_refl _

end Transition
end Two
