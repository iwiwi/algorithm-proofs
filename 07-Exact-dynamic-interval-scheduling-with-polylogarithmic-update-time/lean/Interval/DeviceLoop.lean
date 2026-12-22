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
