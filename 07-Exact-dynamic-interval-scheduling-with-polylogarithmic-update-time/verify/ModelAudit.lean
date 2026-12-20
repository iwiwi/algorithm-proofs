module

import Lean
-- Inspect the bodies of generated equality proofs and proof projections.
import all Interval.Endpoint
import all Interval.Markers
import all Interval.Target
import all Interval.OnlineInput
import Interval.FormatTheorem

/- A read-only source audit. Traverse executable local definitions.
Theorems, constructors, inductive recursors and type definitions are
leaves. No output from this tool is an input to a proof. -/

open Lean

namespace InstructionAudit

def localName (n : Name) : Bool :=
  n.getRoot == `Interval || n.toString.startsWith "_private.Interval."

def walk (env : Environment) : Nat → NameSet → List Name → IO Unit
  | _,_,[] => pure ()
  | 0,_,_ => throw (IO.userError "audit traversal bound")
  | f+1,done,n::todo => do
    if done.contains n then return ← walk env f done todo
    let next := done.insert n
    let some c := env.find? n | throw (IO.userError s!"missing {n}")
    if let .opaqueInfo _ := c then throw (IO.userError s!"opaque declaration {n}")
    if let .axiomInfo _ := c then throw (IO.userError s!"unchecked declaration {n}")
    if let .thmInfo _ := c then return ← walk env f next todo
    let some body := c.value? | return ← walk env f next todo
    let deps := body.getUsedConstants.toList
    IO.println (String.intercalate " " (n.toString :: deps.map Name.toString))
    walk env f next ((deps.filter localName) ++ todo)

run_cmd do
  let roots := [
    `Interval.Live.Engine.program, `Interval.Live.Engine.next,
    `Interval.Live.Engine.Device.logStep, `Interval.Live.Engine.Device.boot,
    `Interval.Live.Engine.Device.score, `Interval.Live.Engine.Online.ticket,
    `Interval.Live.Engine.Online.transfer]
  walk (← getEnv) 100000 .empty roots

end InstructionAudit
