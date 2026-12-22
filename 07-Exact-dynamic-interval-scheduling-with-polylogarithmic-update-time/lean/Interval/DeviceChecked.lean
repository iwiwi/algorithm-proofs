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
