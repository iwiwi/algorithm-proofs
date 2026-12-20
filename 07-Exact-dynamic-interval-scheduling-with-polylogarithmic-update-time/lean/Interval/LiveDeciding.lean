module

public import Interval.LiveProbing

@[expose] public section

namespace Interval.Live
open Direct
open Direct.Rope
variable {τ : Domain}

namespace Eval

variable {α β γ : Type}

def now (x : α) : Proc α := ⟨x,.done⟩

def splitOn (u : Proc (Point τ)) : Proc (Choice τ) := ⟨.cut u.value,u.code⟩

def afterOne (a : Proc α) (f : α → Proc γ) : Proc γ :=
  let c := f a.value
  ⟨c.value,(.visit ⋄ a.code) ⋄ c.code⟩

def afterTwo (a : Proc α) (b : Proc β) (f : α → β → Proc γ) : Proc γ :=
  let c := f a.value b.value
  ⟨c.value,((.visit ⋄ a.code) ⋄ b.code) ⋄ c.code⟩

variable {x : α} {y : β} {z : γ} {a : Proc α} {b : Proc β} {i j k : Nat}

theorem now_ok (x : α) : Visits (now x) x 0 :=
  ⟨rfl,rfl,Nat.le_refl _⟩

theorem splitOn_ok {r : Proc (Point τ)} {x : Point τ} (q : Visits r x i) :
    Visits (splitOn r) (.cut x) i := ⟨congrArg Choice.cut q.eq,q.ticks,q.space⟩

theorem afterOne_ok {f : α → Proc γ} (l : Visits a x i) (c : Visits (f x) z k) :
    Visits (afterOne a f) z (1+i+k) := by
  simp only [afterOne,l.eq]
  exact ⟨c.eq,by simp only [Trace.time,l.ticks,c.ticks],
    by simp only [Trace.high]; have := l.space; have := c.space; omega⟩

theorem afterTwo_ok {f : α → β → Proc γ}
    (l : Visits a x i) (r : Visits b y j) (c : Visits (f x y) z k) :
    Visits (afterTwo a b f) z (1+i+j+k) := by
  simp only [afterTwo,l.eq,r.eq]
  exact ⟨c.eq,by simp only [Trace.time,l.ticks,r.ticks,c.ticks],
    by simp only [Trace.high]; have := l.space; have := r.space; have := c.space; omega⟩

abbrev Decider (τ : Domain) := Point τ → Point τ → Proc (Choice τ)

def combining (u v : Face τ) : Decider τ := fun a b =>
  afterTwo (inspectFace u a) (inspectFace u b) fun l r =>
    if l.count ≠ r.count then splitOn (seekFace u r.count .bot)
    else afterTwo (inspectFace v l.last) (inspectFace v r.last) fun p q =>
      let s := p.add l.count
      let t := q.add r.count
      if s.count ≠ t.count then splitOn (both u v l.count t.count .bot)
      else if s.count < 2 then now (.use .clear)
      else afterOne (probing u v a b) fun hit =>
        match hit with
        | none => now (.use .clear)
        | some h =>
          if s.last = t.last then now (.use (.paint s))
          else splitOn (both u v l.count s.count (Tick.crossPoint s h))

def changing (old : Rope τ) (y : Point τ) (fresh : Decider τ) : Decider τ := fun a b =>
  afterTwo (plain old a) (plain old b) fun l r =>
    if l.count < 2 then now (.use .clear)
    else if r.count < 2 then splitOn (inverse 1 .bot old .bot)
    else if l.count ≠ r.count then splitOn (inverse r.count .bot old .bot)
    else if ¬y.lt l.last = true ∧ ¬r.last.lt y = true then
      if l.last = r.last then fresh a b
      else splitOn (inverse l.count (Tick.crossPoint l y) old .bot)
    else now (.use .keep)

def Decides (f : Decider τ) (test : DecideAt τ) (ticks : Tick.Price τ) :=
  ∀ a b, Visits (f a b) (test a b) (ticks a b)

theorem combining_ok (u v : Face τ) :
    Decides (combining u v) (joinTest u v) (joinCost u v) := by
  intro a b
  simp only [combining,joinTest,joinCost]
  refine afterTwo_ok (face_ok u a) (face_ok u b) ?_
  split
  · exact splitOn_ok (seekFace_ok ..)
  refine afterTwo_ok (face_ok v _) (face_ok v _) ?_
  split
  · exact splitOn_ok (both_ok ..)
  split
  · exact now_ok _
  refine afterOne_ok (probing_ok u v a b) ?_
  cases Live.probe u v a b with
  | none => exact now_ok _
  | some h =>
    dsimp only
    split
    · exact now_ok _
    · exact splitOn_ok (both_ok ..)

theorem changing_ok {f : Decider τ} {test : DecideAt τ} {ticks : Tick.Price τ}
    (ok : Decides f test ticks) (old : Rope τ) (y : Point τ) :
    Decides (changing old y f) (updateTest old y test) (updateCost old y ticks) := by
  intro a b
  simp only [changing,updateTest,updateCost]
  refine afterTwo_ok (plain_ok old a) (plain_ok old b) ?_
  split
  · exact now_ok _
  split
  · exact splitOn_ok (inverse_ok ..)
  split
  · exact splitOn_ok (inverse_ok ..)
  split
  · split
    · exact ok a b
    · exact splitOn_ok (inverse_ok ..)
  · exact now_ok _

end Eval
end Interval.Live
