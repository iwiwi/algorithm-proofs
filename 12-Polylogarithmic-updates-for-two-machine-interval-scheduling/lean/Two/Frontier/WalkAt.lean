module
public import Two.Frontier.Walk

@[expose] public section
namespace Two.Walk
open Orchard Agenda

structure Assembled (a : Walk) (f : Orchard) : Prop where
  ready : (a.trans f).Prepared a.src.P a.src.tag a.src.H a.src.depth a.src.rank a.d a.e
    a.w.mass a.w.n
  product : Combine a.dst ((a.trans f).newL.last a.e) ((a.trans f).newR.last a.e)

variable {a : Walk} {f : Orchard} {x : Deck} {t : Token} {l r : Orchard}

theorem Valid.pin (v : a.Valid (leaf x t)) :
    (a.token t).Live a.src.P a.src.H a.e a.dst.jobs ∧ (a.token t).Small a.e := by
  have p := (Good.eq_1 ..).mp v.good
  exact ⟨p.2.2.1.update v.ok.valid.pos v.tick a.w.low v.ok.same (a.w.wide p.2.1),
    p.2.2.2.1.update v.tick _ _ _ _⟩

theorem Valid.pulse (v : a.Valid f)
    (y : Combine a.dst ((a.trans f).newL.last a.e) ((a.trans f).newR.last a.e)) :
    ((a.trans f).signals a.src.P a.src.tag).fresh =
      pulse a.dst.P (Duo.ofJobs a.dst.P a.dst.jobs).f (active a.dst.tag a.dst.p) := by
  have m := y.1
  rw [Ribbon.last,Ribbon.last,v.tick.len,←a.keep f] at m
  rw [←m]
  simp only [Transition.signals,Transition.born,a.point]
  rfl

theorem Valid.stable (v : a.Valid f)
    (y : Combine a.dst ((a.trans f).newL.last a.e) ((a.trans f).newR.last a.e))
    (z : a.w.mass=0) (p : 0<(a.trans f).volume a.d a.w.mass) :
    ((a.trans f).signals a.src.P a.src.tag).fresh = ((a.trans f).prior.site a.d.len).base.onSet := by
  rw [a.vol,volume,z,Agenda.arrive,Nat.add_zero] at p
  have j := v.ok.equal z
  have k := v.good.crown.pulseAt (Nat.lt_of_lt_of_le p (a.d.narrows _ (Nat.zero_le _)))
  rw [j.1,j.2] at k
  rw [v.pulse y,a.prior,k]
  rfl

theorem Valid.low (v : a.Valid (leaf x t)) : a.Assembled (leaf x t) := by
  have q := v.good
  rw [Good] at q
  have z := q.2.1
  have e : a.dst.h=0 := z
  have u := v.ok.valid
  have y := v.ok.ready
  have k := Zone.bottom z
  have w := Combine.leaf y e v.pin.1
  refine ⟨⟨q.1.loc,v.tick,a.w.bound,a.w.low,a.w.funded,?_,Ribbon.vacant u.pos ..,?_,v.stable w⟩,w⟩
  · rw [k.2.1,k.2.2]
    exact v.pin.1.valid u.pos u.large y.legal.valid (y.leaf e)
  rw [k.2.1]
  exact ⟨a.w.mass,0,a.w.n,0,Nat.le_refl _,Nat.le_refl _,
    q.2.2.1.alter u.pos v.tick u.legal.valid (u.leaf z) a.w.low a.dst.jobs,
    Ribbon.noCharge ..⟩

theorem Valid.high (v : a.Valid (node x l r))
    (s : (a.kid false).Finished l) (u : (a.kid true).Finished r) :
    a.Assembled (node x l r) := by
  have q := v.good
  rw [Good] at q
  have h := q.2.1
  have h' : 0<a.dst.h := h
  have i : ((a.kid false).next l).Crown (a.dst.kid false) a.e := s.good.crown
  have j : ((a.kid true).next r).Crown (a.dst.kid true) a.e := u.good.crown
  have w := Accurate.join v.ok.ready h' i.exact j.exact
  refine ⟨⟨q.1.loc,v.tick,a.w.bound,a.w.low,a.w.funded,i.below h',j.below h',?_,v.stable w⟩,w⟩
  exact ⟨_,_,_,_,v.ok.mass h,Nat.le_of_eq (Motion.points h),s.below h,u.below h⟩

theorem Assembled.marks (g : a.Assembled f) (v : a.Valid f) :
    (a.trans f).finalMarks a.src.P a.src.tag := by
  have q := g.product.correct v.ok.ready
  rw [Ribbon.last,Ribbon.last,v.tick.len,←a.keep f,←show (a.trans f).point=a.dst.p from a.point f] at q
  exact q

theorem Assembled.charge (g : a.Assembled f) :
    f.own a.src a.d+(a.run f).fee ≤ (a.next f).own a.dst a.e := by
  have q := g.ready.charge
  rw [a.prior,a.before f |>.1,a.before f |>.2,a.after f |>.1,a.after f |>.2] at q
  rw [own,own,price,top]
  exact q

theorem Assembled.changed (g : a.Assembled f) (v : a.Valid f) :
    (a.old f).Alter a.src.P a.src.H (a.src.depth+1) a.d a.k
      a.w.mass a.w.n (a.new f) (a.run f).events := by
  have q := (g.ready.advance (fun _ => g.marks v)).2
  rw [a.prior,a.keep] at q
  rw [new,showTo,top,release]
  exact q

theorem Assembled.invoices (g : a.Assembled f) :
    Machine.affordable (a.old f) (a.new f) (a.run f).events a.k (a.run f).fee := by
  have q := g.ready.fit (Nat.le_refl _)
  rw [a.prior,a.keep] at q
  rw [new,showTo,top,release,price]
  exact q

theorem Assembled.crown (g : a.Assembled f) (v : a.Valid f) :
    (a.next f).Crown a.dst a.e := by
  have p := v.good.crown
  refine ⟨?_,?_,?_,?_⟩
  · have q := (g.ready.advance (fun _ => g.marks v)).1
    rw [(a.after f).1,(a.after f).2] at q
    rw [top]
    exact q
  · have q : (a.trans f).prior.Clean a.src.P a.d := by rw [a.prior]; exact p.safe
    have m : clean a.src.P (a.trans f).point := by rw [a.point]; exact v.ok.ready.mark
    rw [top]
    exact g.ready.clean q m
  · simp only [here,showTo,top,Ribbon.last,Deck.ribbon,Site.face]
    by_cases b : (a.trans f).volume a.d a.w.mass=0
    · have z := b
      rw [a.vol] at z
      have y := v.ok.equal ((billable ..).mp z).1
      have d := p.exact
      rw [Accurate,y.1,show a.src.p=a.dst.p from y.2] at d
      rw [send,g.ready.tail b,a.prior]
      exact d
    rw [send,g.ready.last (Nat.pos_of_ne_zero b)]
    have q := g.product
    rw [Ribbon.last,Ribbon.last,v.tick.len,←a.keep f] at q
    rw [Transition.born,a.point]
    exact q

  · rw [top,send]
    by_cases b : (a.trans f).volume a.d a.w.mass=0
    · have z := b
      rw [a.vol,volume] at z
      have m := ((billable ..).mp z).1
      have j := v.ok.equal m
      rw [g.ready.tail b,a.prior]
      have width : ((a.trans f).send a.src.P a.src.tag a.d a.w.mass).width =
          a.d.renew f.head.width a.k a.w.mass := by
        rw [Transition.send,ite_eq_left b,Transition.skip,Transition.width,a.prior,a.keep]
      rw [width,v.tick.added _ _ (Nat.zero_le _),m,Nat.add_zero]
      intro h
      have w := p.pulseAt h
      rw [j.1,j.2] at w
      exact w
    intro _
    rw [g.ready.last (Nat.pos_of_ne_zero b)]
    exact v.pulse g.product

end Two.Walk
