module

public import Interval.DevicePrice

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Device

open Storage (after entry Account Banks)

/-- A statement exclusively about this implementation. The two banks
in the conclusion include every dead cell up to the end of the call. -/
structure Ledger (w : Params) (a : Action τ) (v : Done τ) (c : Banks τ)
    (t h d : Nat) : Prop where
  path : Storage.Pathway (Storage.prior a) (entry w a) c (.halt v) t h d
  clockBound : t ≤ clock w.n
  driver : execute w a = .halt v
  meter : inspect w a = (.halt v,expected (entry w a) t h)
  state : (run w a).state = v.state
  answer : (run w a).answer = v.state.cached
  live : c.live = v.state.mem
  released : c.cold.length = v.dropped
  writes : a.old + d = v.state.mem.length + v.dropped
  writeBound : d ≤ 5*t
  hosts : a.prior + Host.made (entry w a) t = Phys.host v.state.ctl +
    retired v + Host.cleared (entry w a) t
  leases : Scratch.acquired (entry w a) t = Scratch.released (entry w a) t
  work : (run w a).work = t + d + v.dropped + retired v + 2 +
    Host.made (entry w a) t + Host.cleared (entry w a) t +
    Scratch.acquired (entry w a) t + Scratch.released (entry w a) t
  peak : (run w a).peak = 4096*(32 + a.input + c.count + h + a.prior + Host.made (entry w a) t)
  during : ∀ i, i < t → fits w a i

def Checked (w : Params) (a : Action τ) : Prop :=
  ∃ v c t h d, Ledger w a v c t h d

structure Refines (w : Params) (a : Action τ) : Prop where
  exactLedger : Checked w a
  state : (run w a).state = (Engine.run w a).state
  answer : (run w a).answer = (Engine.run w a).answer
  time : (run w a).work ≤ 32*(Engine.run w a).work
  space : (run w a).peak ≤ (Engine.run w a).peak

theorem refine_call {w : Params} {a : Action τ} (ok : Host.Prepared w a)
    (paid : Receipt w a (Engine.run w a)) : Refines w a := by
  obtain ⟨v,c,t,h,d,p⟩ := Storage.actual paid
  obtain ⟨state,answer,time,space⟩ := price p
  obtain ⟨wt,pk⟩ := cost ok p
  have host := (Host.precise ok p).1
  have cons := p.conservation
  rw [p.state] at host cons
  exact ⟨⟨v,c,t,h,d,p.path,p.clockBound,(complete p).1,measured p,state.trans p.state,
      answer.trans p.answer,p.live,p.released,cons,p.bounded,host,(Scratch.complete p).1,
      time,space,fun _ lt => inside p lt⟩,
    state,answer,wt,pk⟩

end Device
end Engine
end Interval.Live
