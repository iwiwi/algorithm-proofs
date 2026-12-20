module

public import Interval.LiveWidth

@[expose] public section

namespace Interval.Live
open Direct
open OrderedKeys (Token Tree Slots finish)
variable {τ : Domain}

namespace Eval

abbrev Answer (τ : Domain) := Store τ × Nat

def answer (u : Core τ) (a first delta : Nat) : Proc (Answer τ) :=
  let count := readCount u.frames
  ⟨(⟨u,a,first,delta,count.value⟩,count.value),call count.code⟩

def install (a : Nat) (p : Proc (Packet (Core τ))) : Proc (Answer τ) :=
  let z := answer p.value.out a p.value.heap 0
  ⟨z.value,call (p.code ⋄ z.code)⟩

def settle (w : Params) (s : Store τ) (v : Packet (Core τ)) : Proc (Answer τ) :=
  let a := s.age+1
  let delta := s.delta+v.heap
  if a < w.n then
    if delta < capacity w then answer v.out a s.seed delta
    else install a (refreshing v.out)
  else install 0 (resetting w v.out)

def enter (w : Params) (xs : Pool τ.T) : Proc (Answer τ) :=
  let p := param w
  let z := install 0 (opening p.value xs)
  ⟨z.value,call (p.code ⋄ z.code)⟩

def update (w : Params) (s : Store τ) (e : Edit τ.T) : Proc (Answer τ) :=
  let p := param w
  let v := staging p.value s.core e
  let z := settle p.value s v.value
  ⟨z.value,call (p.code ⋄ v.code ⋄ z.code)⟩

/-- The entire cached result is available by one bounded access. -/
def quick (s : Store τ) : Proc Nat := output s.cached

theorem quick_ok (s : Store τ) : Visits (quick s) (Live.read s) 1 :=
  output_ok _

theorem answer_ok (u : Core τ) (a first delta : Nat) :
    Exact (answer u a first delta)
      (⟨u,a,first,delta,report u.frames⟩,report u.frames)
      (1+reportCost u.frames) 1 := by
  obtain ⟨v,t,h⟩ := count_ok u.frames
  simp only [answer,v]
  exact ⟨rfl,by simp only [call_time,t],by simp only [call_high]; omega⟩

def allowance (w : Params) (r : RAM.Room) := localSpace w r.arena r.temp+extra w+5

abbrev Evaluates (w : Params) (run : Proc (Answer τ))
    (r : Result (Store τ)) (cap : RAM.Room) :=
  Meets run (r.state,r.answer) r.work (allowance w cap)

theorem enter_ok (w : Params) (xs : Pool τ.T) (size : xs.length ≤ w.n) :
    let u := effective w
    let v := beginEpoch u xs
    Evaluates u (enter w xs) (openStore u xs) (RAM.reserveFor 0 v none) := by
  obtain ⟨p,pt,ph⟩ := param_ok w
  obtain ⟨e,t,h⟩ := opening_ok (effective w) xs size
  obtain ⟨b,bt,bh⟩ :=
    answer_ok (beginEpoch (effective w) xs).core 0 (beginEpoch (effective w) xs).heap 0
  simp only [enter,p,install,e,b,openStore,finishResult]
  refine ⟨rfl,?_,?_⟩
  · simp only [call_time,Trace.time,pt,bt,timeOut]
    omega
  · simp only [call_high,Trace.high,allowance,RAM.reserveFor,localSpace,extra] at *
    omega

end Eval
end Interval.Live
