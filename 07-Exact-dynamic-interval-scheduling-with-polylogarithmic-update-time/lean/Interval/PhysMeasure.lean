module

public import Interval.PhysSettlement

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Width
open OrderedKeys (Token Tree Slots finish)
variable {τ : Domain}

namespace Phys

structure Realizes (n : Nat) (y : Result (State τ)) (r : Result (Store τ))
    (before : Nat) : Prop where
  rep : Matches n y.state r.state
  returned : y.answer = y.state.cached
  output : y.answer = r.answer
  time : y.work+outstanding y.state ≤ before+22*r.work
  space : y.peak ≤ r.peak

variable {h : Heap τ} {w : Params} {v : Transaction τ} {cap : Room}
  {r : Result (Store τ)} {z : Publication τ} {e : Proc (Answer τ)}
  {incoming prior release : Nat}

theorem measure_ok (publ : Published h w v cap z r) (code : z.code = e.code)
    (eval : Evaluates w e r cap) (inbound : incoming ≤ w.n) (first : prior ≤ hostCap w)
    (middle : outsideCore v.core ≤ hostCap w)
    (last : outsideCore r.state.core ≤ hostCap w)
    (hostTime : outsideCore r.state.core+release ≤ prior+r.work) :
    Realizes w.n (measure w h.length incoming prior (outsideCore v.core) release z) r
      (h.length+prior) := by
  obtain ⟨c,mem,freed⟩ := publ.cycle
  have bound := Model.local_bound c eval inbound first middle last hostTime
  have time := bound.time
  have peak := bound.space
  simp only [Model.accountFor,Model.outstanding,Cycle.writes,Cycle.high,mem,freed] at time peak
  refine ⟨publ.matchState,rfl,publ.answer,?_,?_⟩
  · simp only [measure,outstanding,code,publ.matchState.ctl.host]
    exact time
  · simp only [measure,code,publ.matchState.ctl.host]
    exact peak

theorem start_ok (w : Params) (xs : Pool τ.T) (valid : Valid w.n xs) :
    Realizes w.n (start w xs) (openStore (effective w) xs) 0 := by
  obtain ⟨_,_,_,_,i,_⟩ := openStore_ok (effective_ok w).1 valid []
  have host := Model.host_live i (shape_init _ _)
  obtain ⟨a,b,m⟩ := install_ok (w:=effective w) (effective_ok w).1 valid
  have p := (param_ok w).eq
  simp only [start,p,m]
  refine measure_ok (z:=present (opening (effective w) xs) (param w)) (prior:=0)
    (release:=0) (a.recode rfl rfl) ?_ (enter_ok w xs valid.2.1) valid.2.1
    (Nat.zero_le _) host host ?_
  · simp only [present,wrap,b,Eval.enter,p]
  · have := host_init (effective w) xs
    simp only [openStore,finishResult]; omega

theorem edit_ok {p : State τ} {s : Store τ} {xs : Pool τ.T} {es : List (Edit τ.T)}
    {d : Edit τ.T} {c : Nat}
    (i : Invariant (effective w) s xs (d::es) c)
    (matchState : Matches w.n p s)
    (shape : Shape (effective w).w s.core.slots) (legal : Legal w.n xs d) :
    Realizes w.n (edit w p d) (advance (effective w) s d) (outstanding p) := by
  obtain ⟨_,_,_,_,after,_⟩ := advance_ok (effective_ok w).1 i legal
  obtain ⟨_,_,world,plan,active,_⟩ := i.ledger
  have small := (effective_ok w).1
  have known := (plan.next i.young).1
  obtain ⟨_,_,_,mid,_⟩ := Live.stage_ok world small active i.young legal known
  have a := staging_ok (w:=effective w) matchState.clean small matchState.ctl active i.young legal
  have val := (Eval.staging_ok world active i.young legal known).eq
  have exec := a.execute (v:=stage (effective w) s.core d) val
  obtain ⟨r,code⟩ := settle_ok (w:=effective w) matchState small exec (stage_le _ _ _) mid i.young
  have paramEq := (param_ok w).eq
  simp only [edit,paramEq,matchState.ctl.host,exec.out.host,matchState.age]
  rw [outstanding,matchState.ctl.host]
  refine measure_ok
    (z:=publish (effective w) p (staging (effective w) p.mem p.ctl d) (param w))
    (prior:=outsideCore s.core) (incoming:=1) (release:=oldHost (effective w) s d)
    (r.recode rfl rfl) ?_ (update_ok i legal) w.pos
    (Model.host_live i shape) (host_bound mid i.young (shape_stage shape d).1)
    (Model.host_live after (shape_edit shape d)) (host_step i shape d)
  simp only [publish,Eval.update,paramEq,a.code,val,code]

end Phys
end Interval.Live
