module
public import Two.Frontier.BirthSite

@[expose] public section
namespace Two
open Keys Duo Lamp Change

namespace Site

def nextCore (P : Int) (l r pr : Face) (x : Site) := x.edge.data.feed (l.box P r pr)
def revised (P : Int) (l r : Face) (x : Site) (add : Keys) : Lamp :=
  ⟨(l.product r).duo,(l.product r).mark,x.base.seen.more (l.plan P r),
    (x.base.onSet.union add).union (x.base.seen.more (l.plan P r)).fronts,none⟩

def persist (P : Int) (b : Bool) (l r pr : Face) (x : Site) (add : Keys) (z : Site) : Site :=
  let t := revised P l r x add
  let d := nextCore P l r pr x
  let k := x.edge.other.union (wire P r.val l.sent r.sent d z.shadow t).keys
  ⟨t,true,x.exposed.mix (reveal b t),
    ⟨d,k⟩,Witness.includeNew P (t.light P b) (z.base.light P b) x.sent k⟩

variable {P : Int} {b : Bool} {l r pr : Face} {x z : Site} {inc : Keys}

theorem nextFits (hp : 0 < P) (h : r.Good P) (w : Good P b x) :
    Fits P l r (persist P b l r pr x inc z) :=
  ⟨rfl,rfl,(h.plan hp l).put (show x.base.seen.pure.Valid P from w.base.inside),
    fun e => Bool.noConfusion e⟩

theorem nextWall (hp : 0 < P) (h : r.Good P) (w : Good P b x) (v : Good P b z) :
    FullWall P l r pr z (persist P b l r pr x inc z) := by
  have e := (h.box hp l pr).put w.view.inside.1
  let t := persist P b l r pr x inc z
  exact ⟨e,w.view.inside.2.union (h.shell hp l t e.valid v.shadow),
    fun _ m => (mem_union ..).mpr (.inr m)⟩

theorem revisedOk (hp : 0 < P) (u : l.Good P) (v : r.Good P)
    (w : Good P b x) (a : Inside P inc) :
    (revised P l r x inc).Ok P := by
  have e := (v.plan hp l).put (show x.base.seen.pure.Valid P from w.base.inside)
  exact ⟨(u.product v).core,(u.product v).residual,u.flags hp v (t:=x.base.seen.more
    (l.plan P r)) e,e.valid,(w.base.active.union a).union e.valid.1⟩

theorem revealValid {t : Lamp} (h : t.Ok P) (b : Bool) : (reveal b t).Valid P := by
  refine ⟨h.inside.1.union h.active,h.inside.2.1,?_⟩
  cases b
  · exact h.inside.2.2
  · exact fun _ x => (not_mem _ x).elim

theorem expose {t : Lamp} (h : t.Ok P) (m : Marks) (c : Bool) (e : t.cap = none)
    (full : t.Full) : Tags P t.duo (t.light P c) (m.mix (reveal c t)) := by
  have r : Tags P t.duo (t.light P c) (reveal c t) := by
    cases c with
    | true =>
      have q : t.light P true = t.mixed P := by
        funext v; simp [Lamp.light,effect,mixed,Lamp.q,e,clamp]
      rw [q]
      have f := h.flags.upper t.onSet
      refine ⟨f.above,f.low,f.high,?_⟩
      intro x lo hi
      have y : Supports P t.onSet (t.duo.f x) :=
        ((mem_union ..).mp (f.low x lo)).elim (full _) id
      rw [mixed,Lamp.q,mode,ite_eq_left y] at hi
      omega
    | false =>
      have u := h.flags
      exact ⟨u.above,fun _ q => (mem_union ..).mpr (.inl (u.low _ q)),u.high,u.mid⟩
  exact ⟨r.above,fun _ q => (mem_union ..).mpr (.inr (r.low _ q)),
    fun _ q => (mem_union ..).mpr (.inr (r.high _ q)),
    fun _ q f => (mem_union ..).mpr (.inr (r.mid _ q f))⟩

theorem nextGood (hp : 0 < P) (u : l.Good P) (v : r.Good P)
    (w : Good P b x) (prev : Good P b z) (a : Inside P inc) :
    Good P b (persist P b l r pr x inc z) := by
  have h := revisedOk hp u v w a
  have e := nextWall (pr:=pr) (l:=l) (inc:=inc) hp v w prev
  exact ⟨h,⟨Triple.mark_ok hp h (u.product v).front (u.product v).marked b,
    expose h x.exposed b rfl (fun _ m => (mem_union ..).mpr (.inr m)),
    w.view.mask.mix (revealValid h b),⟨e.1.valid,e.2.1⟩,
    w.view.insideSent.union (Witness.inside e.2.1 _ _)⟩,
    fun _ => ⟨rfl,fun _ m => (mem_union ..).mpr (.inr m),
      fun _ m => (mem_union ..).mpr (.inr m),fun _ m => (mem_union ..).mpr (.inr m)⟩,
    fun e => Bool.noConfusion e,fun _ _ m => (mem_union ..).mpr (.inr m),by
      intro hb
      ext j
      simp only [persist,Marks.mix,reveal,revised,mem_union,w.exactSet hb]
      grind,by
      intro hb
      have g : (x.exposed.mix (reveal b (revised P l r x inc))).middle = x.exposed.middle := by
        ext; simp [Marks.mix,reveal,hb]
      exact Nat.le_trans (Nat.le_of_eq (congrArg Keys.size g)) (w.smallMiddle hb),by
      intro y m
      rcases (mem_union ..).mp m with u|u
      · exact (mem_union ..).mpr (.inl (w.subset y u))
      exact ((mem_keep ..).mp u).1⟩

def covered (P : Int) (x z : Site) :=
  ∀ a, x.base.q P a ≤ z.base.q P a

theorem unit_above (_hp : 0 < P) (v : x.Good P b) : covered P x unit := by
  intro a
  have t : unit.base.q P a = a := by simp [unit,q,mode,Triple.unit]
  rw [t]
  exact Int.le_trans (v.base.jobs.mode_le _).2 (v.view.ok.front _)

theorem older {a c : Face} (hp : 0 < P) (u : l.Good P) (v : r.Good P)
    (m : a.Good P) (n : c.Good P) (q : l.Peer P a) (f : r.Peer P c)
    (w : FullWall P l r c z x) (i : Fits P l r x) (j : Fits P a c z)
    (o : ∀ t ∈ x.base.onSet, t ∈ z.base.onSet)
    (r : ∀ t ∈ x.edge.data.mid, t ∈ z.base.onSet) :
    covered P x z := by
  have b := q.supply hp u v m n f w.1
  have h := (m.product n).core
  rw [←i.duo,←j.duo] at b
  rw [←j.duo] at h
  exact b.higher h (fun _ => o _) (fun _ => r _)

end Site
end Two
