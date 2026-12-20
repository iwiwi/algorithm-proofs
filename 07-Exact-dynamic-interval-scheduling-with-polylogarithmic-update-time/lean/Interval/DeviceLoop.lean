module

public import Interval.ScratchTotal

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

abbrev CodeState (τ : Domain) := Config τ .finished

/-- Execution without resource observations. No clock test except
the loop bound, which will be proved sufficient before each call. -/
def pilot : Nat → CodeState τ → CodeState τ
  | 0,x => x
  | _+1,.halt v => .halt v
  | n+1,.live i s => pilot n (next (program τ) (.live i s))

def execute (w : Params) (a : Action τ) := pilot (clock w.n) (entry w a)

/-- The observer is not read by any dispatcher. Its saved field is
maintained by push and pop, without scanning the stack. -/
structure Meter where
  steps : Nat
  saved : Nat
  high : Nat
  made : Nat
  cleared : Nat
  acquired : Nat
  released : Nat

def held : CodeState τ → Nat
  | .live _ s => s.space
  | .halt _ => 0

def advanceHeld (x : CodeState τ) (n : Nat) :=
  match x with
  | .live (.push _ k) _ => k.charge+n
  | .live (.ret _) (.more k _) => n-k.charge
  | _ => n

def active (x : CodeState τ) (n : Nat) :=
  match x with
  | .live i _ => i.space + n
  | .halt _ => 0

theorem held_step (x : CodeState τ) :
    advanceHeld x (held x) = held (next (program τ) x) := by
  cases x with
  | halt => rfl
  | live i s =>
    cases i with
    | go | push => rfl
    | ret v =>
      cases s with
      | empty => rfl
      | more k s => exact Nat.add_sub_cancel_left _ _

theorem active_eq (x : CodeState τ) : active x (held x) = scratch x := by
  cases x <;> rfl

def logStep (x y : CodeState τ) (m : Meter) : Meter :=
  let now := active x m.saved
  let extra := Scratch.reserve x
  let g := advanceHeld x m.saved
  ⟨m.steps+1,g,max m.high now,m.made + Host.fresh x,m.cleared + Host.release x,
    m.acquired + extra,m.released + (now + extra - active y g)⟩

def profile : Nat → CodeState τ → Meter → CodeState τ × Meter
  | 0,x,m => (x,m)
  | _+1,.halt v,m => (.halt v,m)
  | n+1,.live i s,m =>
    let x := Config.live i s
    let y := next (program τ) x
    profile n y (logStep x y m)

def boot (x : CodeState τ) : Meter := ⟨0,0,0,0,0,active x 0,0⟩

def inspect (w : Params) (a : Action τ) :=
  profile (clock w.n) (entry w a) (boot (entry w a))

theorem projection (n : Nat) (x : CodeState τ) (m : Meter) :
    (profile n x m).1 = pilot n x := by
  induction n generalizing x m with
  | zero => rfl
  | succ n ih =>
    cases x with
    | halt => rfl
    | live => exact ih _ _

theorem erasure (w : Params) (a : Action τ) :
    (inspect w a).1 = execute w a := projection ..

end Device
end Engine
end Interval.Live
