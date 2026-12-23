module
public import Two.Frontier.QuietRow

@[expose] public section
namespace Two.Transition
open Keys Duo Agenda

variable {P : Int} {b : Bool} {H h j i a n : Nat} {d e : Agenda} {t : Transition}

theorem Prepared.calmBudget (v : t.Prepared P b H h j d e a n) (z : t.Calm d a)
    (s : 1 ≤ i) (u : i ≤ t.keep) :
    H*((t.skip d a).site i).base.spill.size ≤
      Relay.allowance e (t.skip d a).width ((t.skip d a).bills P t.newL t.newR) H i := by
  have m := v.old.state.allowance i s (Nat.le_trans u v.next.stop)
  have f : ∀ q, t.keep < q → q ≤ d.len → t.prior.bills P t.left t.right q = 0 := by
    intro q l r
    have y := v.old.live.zeroTail z.cold l r
    have m := v.old.smallBill (i:=q) (by have := v.next.start; omega) r
    change t.prior.width q + d.after t.prior.width q = 0 at y
    rw [y,Nat.mul_zero] at m
    exact Nat.eq_zero_of_le_zero (Nat.le_of_mul_le_mul_left
      (show _ ≤ H*0 by rw [Nat.mul_zero]; exact m) v.old.large.pos)
  have y := portion_eq (i:=t.keep) (j:=d.len) (f:=t.prior.bills P t.left t.right)
    (g:=fun _ => 0) f
  rw [portion_zero] at y
  have p : portion i (t.prior.bills P t.left t.right) t.keep =
      portion i ((t.skip d a).bills P t.newL t.newR) t.keep := by
    apply portion_eq
    intro q _ r
    rw [Deck.bills,Deck.bills,z.before r]; rfl
  rw [(z.prior u).1,Relay.allowance,(z.shift v.next u).1,z.fixed v.next u,v.next.len,portion_succ _ u]
  rw [Relay.allowance,portion_split _ u v.next.stop,y,p,Nat.add_zero] at m
  rw [Nat.mul_add H (portion ..)]
  omega

theorem Prepared.sleeping (v : t.Prepared P b H h j d e a n) (z : t.Calm d a) :
    (t.skip d a).State P b H e t.newL t.newR := by
  have vo := v.old.state
  have u := v.next.start
  have k := v.next.stop
  have h := v.next.len
  have y := vo.cold _ u k z.cold
  have f := vo.ready _ u k
  have q := v.old.right.ok _ k
  have hp := v.old.pos
  have g : (t.skip d a).site (t.keep+1)=(t.prior.site t.keep).echo :=
    ite_eq_right (by omega)
  have r : (t.skip d a).alarm (t.keep+1)=0 := ite_eq_right (by omega)
  have a₀ (i : Nat) (u : i ≤ t.keep) :=
    (z.prior (show i-1≤t.keep by omega)).1
  refine ⟨(z.prior (Nat.zero_le _)).1.trans vo.unit,fun _ => v.split,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i s l
    by_cases j : i≤t.keep
    · rw [z.before j]; exact vo.ready _ s (Nat.le_trans j k)
    rw [show i=t.keep+1 by omega,z.last]
    exact Site.echo_station hp q y.1 f.own f.fits
  · intro i s l
    by_cases j : i≤t.keep
    · rw [(z.prior j).1,a₀ _ j]; exact vo.peer _ s (Nat.le_trans j k)
    rw [show i=t.keep+1 by omega,g,Nat.add_sub_cancel,(z.prior (Nat.le_refl _)).1]
    exact Site.echo_peer ..
  · intro i s l
    by_cases j : i≤t.keep
    · rw [(z.prior j).1,a₀ _ j]; exact vo.active _ s (Nat.le_trans j k)
    rw [show i=t.keep+1 by omega,g,Nat.add_sub_cancel,(z.prior (Nat.le_refl _)).1]
    exact fun _ => id
  · intro i s l
    by_cases j : i≤t.keep
    · rw [Deck.mids,(z.prior j).1,a₀ _ j]; exact vo.watch _ s (Nat.le_trans j k)
    rw [show i=t.keep+1 by omega,Deck.mids,g]
    exact fun _ m => (not_mem _ m).elim
  · intro i s l
    by_cases j : i≤t.keep
    · exact v.calmBudget z s j
    rw [show i=t.keep+1 by omega,g]
    have bound := Nat.mul_le_mul_left H (Nat.le_trans (Lamp.spill_le _) (f.own.cold y.1).1)
    rw [Nat.mul_one] at bound
    exact Nat.le_trans bound (Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..))
  · intro i s l
    by_cases j : i≤t.keep
    · rw [z.before j,Deck.exposure,z.fixed v.next j,(z.shift v.next j).1,(z.left i j).2,(z.right i j).2,(z.prior j).2]
      exact vo.book _ s (Nat.le_trans j k)
    rw [show i=t.keep+1 by omega,z.last,z.newL.2,z.newR.2,r,←h,Deck.exposure,gone,endTail]
    simp only [amp,Nat.mul_zero,Nat.add_zero]
    exact Site.copyCold hp q y.1 f.own f.fits y.2.2
  · intro i s l w
    by_cases j : i≤t.keep
    · rw [(z.shift v.next j).1] at w
      rw [z.before j,(z.prior j).1,(z.prior j).2]
      exact vo.cold _ s (Nat.le_trans j k) w
    rw [show i=t.keep+1 by omega,z.last,g,r]
    exact ⟨y.1,rfl,y.2.2⟩
  · intro i s l w
    by_cases j : i≤t.keep
    · rw [(z.shift v.next j).2] at w
      rw [(z.prior j).1,a₀ _ j]
      exact vo.blank _ s (Nat.le_trans j k) w
    rw [show i=t.keep+1 by omega,g,Nat.add_sub_cancel,(z.prior (Nat.le_refl _)).1]
  · intro i s l
    by_cases j : i≤t.keep
    · have zero : a = 0 := by have := z.zero; unfold volume arrive at this; omega
      rw [z.before j]
      change Station.Plain _ _ (e.after (d.renew _ _ _) _ / H) _
      rw [v.next.added _ _ j,zero,Nat.add_zero]
      exact vo.plain i s (Nat.le_trans j k)
    rw [show i=t.keep+1 by omega,z.last,Agenda.after,h,portion_self,Nat.zero_div]
    exact (Site.copyCold hp q y.1 f.own f.fits y.2.2).none _

  · intro i s l
    by_cases j : i ≤ t.keep
    · obtain ⟨m₁,m₂⟩ := vo.reserve i s (Nat.le_trans j k)
      have zero : a = 0 := by have := z.zero; unfold volume arrive at this; omega
      obtain ⟨_,_,_,_,_,nm,lx,rx⟩ := v.events
      have := lx.miss i s j
      have := rx.miss i s j
      have := v.edits
      rw [z.before j]
      simp only [before,skip,ite_eq_left j,width,v.next.added _ _ j,renew_at _ _ _ j,zero,Nat.add_zero]
      omega
    have m := v.newReserve
    rw [z.zero] at m
    have small := Nat.le_of_mul_le_mul_left (show H*(t.newL.quota (t.keep+1)+t.newR.quota
        (t.keep+1)) ≤ H*0 by rw [Nat.mul_zero]; exact m) v.old.large.pos
    rw [show i=t.keep+1 by omega,z.last,show (t.skip d a).quota (t.keep+1) = 0
      from ite_eq_right (by omega),Nat.mul_zero]
    refine ⟨Nat.le_trans (Nat.add_le_add small (show _ ≤ 0 from ?_)) (Nat.le_refl _),Nat.zero_le _⟩
    exact Keys.card_diff Keys.empty _

  · intro i s v
    by_cases j : i ≤ t.keep
    · rw [(z.prior j).1,a₀ _ j,(z.prior j).2]
      exact vo.stale i s (Nat.le_trans j k)
    rw [show i=t.keep+1 by omega,g,r]
    exact Nat.zero_le _

theorem Prepared.silent (v : t.Prepared P b H h j d e a n) (z : t.Calm d a) :
    (t.prior.ribbon P b).Alter P H (h+1) d t.keep a n
      ((t.skip d a).ribbon P b) (fun _ => Notice.quiet) := by
  refine ⟨rfl,?_,fun _ _ => Notice.calm ..,?_,?_,?_⟩
  · intro i u
    simp only [Deck.ribbon,(z.prior u).1]
    exact Notice.still (v.old.state.good v.old.pos (Nat.le_trans u v.next.stop)).view
  · intro i _ u
    simp only [Deck.ribbon,(z.prior u).2]
    exact Nat.le_refl _
  · intro _ i u
    exact ⟨congrArg (Site.face P b) (z.prior u).1.symm,(z.prior u).2.symm,rfl⟩

  · intro i _ u
    simp only [Deck.ribbon,skip,ite_eq_left u]
    exact Nat.le_trans (Nat.add_le_add_left (Keys.card_diff Keys.empty _) _) (Nat.le_add_right ..)

end Two.Transition
