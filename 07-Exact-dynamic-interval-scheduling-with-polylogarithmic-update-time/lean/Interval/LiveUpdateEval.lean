module

public import Interval.LivePublishCount

@[expose] public section

namespace Interval.Live
open Direct
open OrderedKeys (Token Tree Slots finish)
variable {τ : Domain}

namespace Eval

variable {w : Params} {v : Transaction τ} {s : Store τ}
  {X : Times τ} {xs : Pool τ.T} {e : Edit τ.T} {c : Nat}

def Settles (w : Params) (v : Transaction τ) (z : Proc (Answer τ))
    (r : Result (Store τ)) (cap : RAM.Room) :=
  z.value = (r.state,r.answer) ∧
    1+line w+v.work+z.code.time ≤ r.work ∧
    1+z.code.high ≤ allowance w cap

theorem installing {p : Proc (Packet (Core τ))} {u : Transaction τ}
    (ok : Finished w p u (extra w+1)) (v : Transaction τ) (a prior : Nat) :
    Settles w v (install a p)
      (finishResult w u.core a u.heap 0 (v.work+u.work)
        (prior+v.heap+u.heap) (max v.temp u.temp))
      (RAM.reserveFor prior v (some u)) := by
  obtain ⟨e,t,h⟩ := ok
  obtain ⟨b,m,n⟩ := answer_ok u.core a u.heap 0
  simp only [Settles,install,e,b,finishResult]
  exact ⟨trivial,by simp only [call_time,Trace.time,m,timeOut]; omega,
    by simp only [call_high,Trace.high,allowance,RAM.reserveFor,localSpace] at *; omega⟩

theorem settle_ok (active : Active w X (s.age+1) v.core xs c) (young : s.age < w.n) :
    Settles w v (settle w s ⟨v.core,v.heap⟩) (close w s v) (RAM.during w s v) := by
  simp only [settle,close,RAM.during,RAM.replacement]
  split
  · split
    · obtain ⟨e,t,h⟩ := answer_ok v.core (s.age+1) s.seed (s.delta+v.heap)
      simp only [Settles,e,finishResult]
      exact ⟨trivial,by simp only [timeOut,t]; omega,
        by simp only [allowance,localSpace]; omega⟩
    · exact installing (refreshing_ok w v.core) v _ _
  · exact installing (resetting_ok active young) v _ _

theorem update_ok {es : List (Edit τ.T)} (inv : Invariant (effective w) s xs (e::es) c)
    (legal : Legal w.n xs e) :
    let u := effective w
    let v := stage u s.core e
    Evaluates u (update w s e) (advance u s e) (RAM.during u s v) := by
  obtain ⟨young,_,_,_,X,_,world,plan,active,_⟩ := inv
  have known := (plan.next young).1
  obtain ⟨p,pt,ph⟩ := param_ok w
  obtain ⟨v,vt,vh⟩ := staging_ok world active young legal known
  obtain ⟨_,_,_,after,_⟩ := Live.stage_ok world (effective_ok w).1 active young legal known
  obtain ⟨r,rt,rh⟩ := settle_ok after young
  simp only [update,p,v,advance]
  refine ⟨r,?_,?_⟩
  · simp only [call_time,Trace.time,pt]
    omega
  · have a : ∀ (s : Store τ) (u : Params) (y : Transaction τ),
        localSpace u y.heap y.temp+extra u+1 ≤ allowance u (RAM.during u s y) ∧
        1+line u ≤ allowance u (RAM.during u s y) := by
      intro x u y
      unfold RAM.during
      cases RAM.replacement u x y <;>
        simp only [allowance,localSpace,RAM.reserveFor,extra] <;> omega
    have := a s (effective w) (stage (effective w) s.core e)
    simp only [call_high,Trace.high]
    omega

end Eval
end Interval.Live
