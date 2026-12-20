module

public import Interval.BankTrace

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Storage

def prior : Action τ → Banks τ
  | .start _ => ⟨[],[]⟩
  | .edit s _ => ⟨[],s.mem⟩

def entry (w : Params) (a : Action τ) : Config τ .finished :=
  .live (.go (a.req w)) .empty

theorem prior_count (a : Action τ) : (prior a).count = a.old := by
  cases a <;> simp [Banks.count,prior,Action.old]

theorem entry_ok (w : Params) (a : Action τ) : valid (prior a) (entry w a) := by
  cases a <;> exact ⟨⟨rfl,rfl⟩,trivial⟩

theorem halt_ok {c : Banks τ} {v : Done τ} (ok : valid c (.halt v)) :
    c.live = v.state.mem ∧ c.cold.length = v.dropped ∧ c.count = footprint v := by
  change v.state.mem = c.live ∧ v.dropped = c.cold.length at ok
  exact ⟨ok.1.symm,ok.2.symm,by rw [Banks.count,footprint,ok.1,ok.2,Nat.add_comm]⟩

variable {w : Params} {a : Action τ} {r : Result (State τ)}

/-- No subtraction of a potential or estimate appears in the write
count. The trace charges for the cold copy throughout a rebuild. -/
structure Account (w : Params) (a : Action τ) (r : Result (State τ))
    (v : Done τ) (c : Banks τ) (t h d : Nat) : Prop where
  path : Pathway (prior a) (entry w a) c (.halt v) t h d
  clockBound : t ≤ clock w.n
  state : r.state = v.state
  answer : r.answer = v.state.cached
  live : c.live = v.state.mem
  released : c.cold.length = v.dropped
  conservation : a.old+d = r.state.mem.length+v.dropped
  bounded : d ≤ 5*t
  work : r.work = t + d + v.dropped + retired v + 2
  peak : r.peak = 4096*(c.count+h+Model.fixed (effective w) a.input a.prior
    (Phys.host v.middle) (Phys.host v.state.ctl))

theorem actual (paid : Receipt w a r) :
    ∃ v c t h d, Account w a r v c t h d := by
  obtain ⟨v,t,h,clock,steps,_,eq⟩ := paid
  obtain ⟨c,d,path⟩ := trace steps (entry_ok w a)
  obtain ⟨live,released,total⟩ := halt_ok path.last
  obtain ⟨size,small⟩ := path.total
  rw [prior_count,total] at size
  subst r
  refine ⟨_,_,_,_,_,path,clock,rfl,rfl,live,released,size,small,?_,?_⟩
  · simp only [charge,← size,Nat.add_sub_cancel_left]
  · rw [total]; rfl

theorem Account.every {v : Done τ} {c : Banks τ} {t h d : Nat}
    (p : Account w a r v c t h d) {i : Nat} (lt : i < t) :
    let x := after (entry w a) i
    ∃ q, valid q x ∧ a.old ≤ q.count ∧ q.count ≤ r.state.mem.length+v.dropped ∧
      scratch x ≤ h ∧
      4096*(q.count+scratch x+Model.fixed (effective w) a.input a.prior
       (Phys.host v.middle) (Phys.host v.state.ctl)) ≤ r.peak := by
  obtain ⟨q,ok,l,rh,sh⟩ := p.path.inside lt
  rw [prior_count] at l
  refine ⟨q,ok,l,?_,sh,?_⟩
  · rw [p.state,← show footprint v = v.state.mem.length+v.dropped from rfl,
      ← (halt_ok p.path.last).2.2]
    exact rh
  · rw [p.peak]; omega

end Storage
end Engine
end Interval.Live
