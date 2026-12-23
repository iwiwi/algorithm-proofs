module
public import Two.Frontier.SizeBound

@[expose] public section
namespace Two

open Machine Cell Label Label.Shelf

/-- Mathematical state for one lifetime of an allocation arena. Only
the starting size, outer age, shelf and integer index are stored. -/
structure Campus where
  m : Nat
  age : Nat
  fees : Nat
  book : Shelf
  g : Grove

namespace Campus
open Clock

def start (s : List Job) : Campus :=
  let a := census (Clock.height s.length) s
  ⟨s.length,0,0,a,a.initialGrove (config s.length)⟩

def conf (z : Campus) := config z.m
def P (z : Campus) := z.conf.P
def bytes (z : Campus) :=
  pair (pair (num z.m) (num z.age)) (pair z.book.bytes (z.g.bytes z.conf))
def reply (z : Campus) := z.g.tape.report z.P
def live (z : Campus) := z.age < z.m+1
def stay (z : Campus) := z.age+1 < z.m+1
instance (z : Campus) : Decidable z.stay := by unfold stay; infer_instance

def spend (z : Campus) := z.m+1+z.age+z.fees+z.g.cost z.conf
def limit (z : Campus) := Clock.limit z.m z.age
def exportList (z : Campus) (u : Request) := u.apply z.book.pool
def script (z : Campus) (u : Request) := z.book.script z.P u
def next (z : Campus) (u : Request) : Campus :=
  ⟨z.m,z.age+1,z.fees+z.book.fee u,z.book.after u,z.g.sweep z.conf (z.script u)⟩

def charge (z : Campus) (u : Request) :=
  if z.stay then z.book.fee u + z.g.total z.conf (z.script u) else z.m+1

def result (z : Campus) (u : Request) :=
  if z.stay then pair (num 0) (z.next u).bytes else pair (num 1) (rawList (z.exportList u))

structure Stable (z : Campus) : Prop where
  book : z.book.Open z.P
  height : z.book.height=Clock.height z.m
  valid : z.g.Good z.conf
  tape : Represents z.P z.g.tape z.book.labels
  live : z.live
  base : z.g.base=z.m
  few : z.book.pool.length≤z.m+z.age
  fees : z.fees+2*z.book.reserve ≤ Clock.unit z.m*z.age
  inner : z.g.age ≤ 2*z.fees

structure Holds (z : Campus) (s : List Job) : Prop extends Stable z where
  perm : z.book.pool.Perm s

variable {z : Campus} {s t : List Job} {u : Request}

theorem begin_ok (v : Clean s) (p : s.Perm t) : (start s).Holds t := by
  have c : 2*(3*s.length)≤capacity (Clock.height s.length) := by
    have := cap s.length; omega
  obtain ⟨w,r,e,g⟩ := census_ok v (width s.length) c
  have a := w.tape
  refine ⟨⟨w,e,Grove.start (config_ok s.length) a.valid,a,?_,?_,?_,?_,?_⟩,r.trans p⟩
  · simp [Campus.live,start]
  · change (Grove.prepare _ _).base=_
    rw [Grove.size _ _ a.valid]; exact w.size.trans r.length_eq
  · simp only [start,Nat.add_zero]; exact Nat.le_of_eq r.length_eq
  · simp [start,g]
  · exact Nat.le_refl 0

namespace Stable
variable (v : z.Stable)
include v

theorem age : z.age≤z.m := current _ _ v.live
theorem fee : z.fees≤Clock.unit z.m*z.age := Nat.le_trans (Nat.le_add_right ..) v.fees
theorem room : z.conf.room (z.g.base+z.g.age) := by
  rw [v.base]; exact Clock.room v.live v.fee v.inner

theorem spend : z.spend ≤ amp (H z.m) 50 1 (z.m+1)+amp (H z.m) 50 4 z.age :=
  Clock.account v.valid v.base v.live v.fee v.inner

theorem exportSize (a : RawLegal z.book.pool u) : (z.exportList u).length+1≤2*(z.m+1) := by
  have := (a.len v.book.clean).1
  have := v.few; have := v.age; unfold exportList; omega

theorem update (a : RawLegal z.book.pool u) : Update z.P z.book u := by
  refine ⟨v.book,a,?_⟩
  rw [Shelf.room,v.height]
  apply Nat.le_trans _ (cap z.m)
  have := (a.len v.book.clean).1; have := v.few; have := v.age; omega

theorem pay (a : RawLegal z.book.pool u) :
    (z.next u).fees+2*(z.next u).book.reserve ≤ Clock.unit z.m*(z.age+1) := by
  have c := (v.update a).charge
  rw [v.height] at c
  have w := v.fees
  rw [Nat.mul_succ]
  simp only [next,Clock.unit] at *
  omega

theorem volume (a : RawLegal z.book.pool u) : (z.next u).g.age≤2*(z.next u).fees := by
  simp only [next,Grove.sweepAge,script]
  have := (v.update a).count
  have := v.inner
  omega

theorem space (a : RawLegal z.book.pool u) (r : z.stay) :
    z.conf.room (z.g.age+(z.script u).length) := by
  have b := Clock.room r (Nat.le_trans (Nat.le_add_right ..) (v.pay a)) (v.volume a)
  simp only [next,Grove.sweepAge] at b
  exact b.sub (Nat.le_add_left ..)

theorem legal (a : RawLegal z.book.pool u) : z.conf.Editable (z.script u) :=
  (v.update a).within rfl

theorem keep (a : RawLegal z.book.pool u) (r : z.stay) : (z.next u).Stable := by
  have h := v.update a
  have y := v.valid.sweep (v.legal a) (v.space a r)
  refine ⟨h.correct.1,h.level.trans v.height,y.1,h.tape v.tape,r,y.2.1.trans v.base,
    ?_,v.pay a,v.volume a⟩
  change (z.book.after u).pool.length ≤ z.m+(z.age+1)
  rw [h.correct.2.length_eq]
  have := (a.len v.book.clean).1; have := v.few; omega

theorem delta (a : RawLegal z.book.pool u) (r : z.stay) :
    z.spend + z.charge u = (z.next u).spend := by
  have := (v.valid.sweep (v.legal a) (v.space a r)).2.2
  rw [charge,ite_eq_left r]
  simp only [Campus.spend,Grove.total,next]
  change _ = z.m+1+(z.age+1)+(z.fees+z.book.fee u)+(z.g.sweep z.conf (z.script u)).cost z.conf
  omega

end Stable

theorem Holds.reply (v : z.Holds s) : Maximum s z.reply :=
  ((v.book.aligned.tests v.book.group).maximum v.tape.report).perm v.perm

theorem Holds.legal (v : z.Holds s) (a : RawLegal s u) : RawLegal z.book.pool u :=
  a.perm v.perm.symm

theorem Holds.after (v : z.Holds s) (a : RawLegal s u) (r : z.stay) :
    (z.next u).Holds (u.apply s) :=
  ⟨v.keep (v.legal a) r,(v.update (v.legal a)).correct.2.trans (u.apply_perm v.perm)⟩

end Campus
end Two
