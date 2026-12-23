module
public import Two.Frontier.Lamp

@[expose] public section
namespace Two
open Keys Duo Change

namespace Lamp

/-- The moving views of the same site have no new input clamp. -/
structure Raises (P : Int) (x y : Lamp) (l : Book) (k : Keys) : Prop where
  start : x.Ok P
  stop : y.Ok P
  duo : Decrease P ⟨x.duo,y.duo⟩ l
  raw : Lifted P ⟨x.raw,y.raw⟩ k
  seen : Marks.Spread P ⟨x.seen,y.seen⟩
  carried : ∀ z ∈ x.onSet, z ∈ y.onSet
  extra : ∀ z ∈ l.mid, z ∈ y.onSet
  blank : y.cap = none

def points (P : Int) (x : Lamp) :=
  (transmit P (adj P x.duo.f) x.onSet).size
def sides (P : Int) (x y : Lamp) (l : Book) :=
  l.rise P x.duo y.duo x.onSet y.onSet
def amount (P : Int) (x y : Lamp) (l : Book) :=
  y.points P+5*l.base.size-x.points P
def changes (P : Int) (x y : Lamp) (l : Book) (k : Keys) :=
  wave P ⟨x.raw,y.raw⟩ ⟨x.q P,y.q P⟩ ⟨x.held,y.held⟩
    ⟨x.margin,y.margin⟩ k (sides P x y l)
def cost (P : Int) (x y : Lamp) (l : Book) (k : Keys) :=
  y.credit P+20*(k.size+(sides P x y l).size)-x.credit P
def unhook (P : Int) (b : Bool) (x y : Lamp) (l : Book) (k : Keys) : Keys :=
  if b then (x.cut P).union (changes P x y l k) else k

variable {P : Int} {x y : Lamp} {l : Book} {k : Keys}

theorem Raises.onSet (h : Raises P x y l k) : Grows P ⟨x.onSet,y.onSet⟩ :=
  ⟨h.start.active,h.stop.active,h.carried⟩

theorem Raises.held (h : Raises P x y l k) : Grows P ⟨x.held,y.held⟩ :=
  h.seen.1.union h.seen.2.1

theorem Raises.margin (h : Raises P x y l k) : Grows P ⟨x.margin,y.margin⟩ :=
  h.seen.2.2.union h.onSet

theorem Raises.q (hp : 0 < P) (h : Raises P x y l k) :
    Lifted P ⟨x.q P,y.q P⟩ (sides P x y l) :=
  ⟨h.start.mode,h.stop.mode,
    (((h.duo.safe.all.union (transmit_inside hp _ _)).union
      (transmit_inside hp _ _)).union h.onSet.add).union (transmit_inside hp _ _),
    h.duo.cmp.rise hp h.start.jobs h.stop.jobs h.start.active h.carried
      (fun _ => h.extra _)⟩

theorem Raises.pay (hp : 0 < P) (h : Raises P x y l k) :
    amount P x y l+x.points P = y.points P+5*l.base.size ∧
    (sides P x y l).size+x.points P+x.onSet.size ≤
      y.points P+y.onSet.size+5*l.weight := by
  have g := (h.duo.reverse hp).onKeys h.onSet
  have j := g.before
  let r := transmit P (fun z => y.duo.f (adj P x.duo.f z)) l.base
  let m := l.moving P x.duo
  let b := y.onSet.diff x.onSet
  have a : r.size ≤ l.base.size := transmit_size ..
  have w : m.size ≤ 2*l.weight := l.moving_le P x.duo
  have u : b.size+x.onSet.size = y.onSet.size := by
    have := h.onSet.rise
    rw [← h.onSet.diff] at this
    exact (Nat.add_comm ..).trans this
  have := card_union m r
  have := card_union (m.union r) b
  let p := gain P x.onSet y.onSet (adj P x.duo.f) (adj P y.duo.f)
  have := card_union ((m.union r).union b) (transmit P y.duo.f p)
  have := transmit_size P y.duo.f p
  have := transmit_size P (adj P x.duo.f) l.base
  simp only [amount,points,flow,zip,inv,lo,map,sides,Book.rise,Book.weight,m,b,r,p] at *
  omega

theorem Raises.top (hp : 0 < P) (h : Raises P x y l k) :
    Lifted P ⟨x.mixed P,y.mixed P⟩ (changes P x y l k) :=
  h.raw.top hp (h.q hp) h.held h.margin h.stop.lower h.stop.upper

theorem Raises.cost (hp : 0 < P) (h : Raises P x y l k) :
    Lamp.cost P x y l k+x.credit P = y.credit P+20*(k.size+(sides P x y l).size) ∧
    (changes P x y l k).size ≤ Lamp.cost P x y l k :=
  ⟨(h.raw.rates hp (h.q hp) h.held h.margin).1,
    (h.raw.rates hp (h.q hp) h.held h.margin).2.1⟩

theorem Raises.light (hp : 0 < P) (h : Raises P x y l k) (b : Bool) :
    Lifted P ⟨x.light P b,y.light P b⟩ (unhook P b x y l k) := by
  cases b with
  | false => exact h.raw
  | true =>
    have q := (h.start.uncap hp).moves
    have u := (h.top hp).moves
    have eq : y.light P true = y.mixed P := by
      funext z
      simp [Lamp.light,effect,h.blank,clamp,mixed,Lamp.q]
    rw [eq]
    refine ⟨h.start.light hp true,h.stop.mixed,(h.start.uncap hp).safe.union
      (h.top hp).safe,fun z => Int.le_trans (q.le z) (u.le z),?_⟩
    intro z e
    apply (mem_union ..).mpr
    by_cases r : x.light P true z = x.mixed P z
    · right
      change x.light P true z ≠ y.mixed P z at e
      change x.light P true z%P ∈ _
      rw [r] at *
      exact u.whereAt _ e
    exact .inl (q.whereAt _ r)

end Lamp
end Two
