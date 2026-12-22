module

public import Interval.OnlineRequests

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Online

/-- Link the entire public run to the exact physical profiles, including
the same released banks and the operands of each internal instruction. -/
def Driven (w : Params) (tight : Narrow w) (a : Engine.Action τ)
    (q : Reply τ) : List (Request τ) → Prop
  | [] => Layout.Paid w a tight ∧ q.server.core = (Device.run w a).state
  | e::es =>
    let z := ticket q.server.pool e
    Layout.Paid w a tight ∧ q.server.core = (Device.run w a).state ∧
      Driven w tight (.edit q.server.core z.edit) (edit w q.server e) es

end Online
end Engine
end Interval.Live
