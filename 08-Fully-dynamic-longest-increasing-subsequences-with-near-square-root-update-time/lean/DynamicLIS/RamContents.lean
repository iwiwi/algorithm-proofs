module

public import DynamicLIS.RamRetired

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace DynamicLIS.Square.RAM
open Machine Dual

variable {K : Type} {x y z : Value K} {a c : Code}
  {i j k m n W t u b lo hi : Nat} {ed : Edit K} {ws xs ys : List K} {A : K}
  {f d r w : Ref K} {last : Bool}

variable {B B' : Buffer K}

variable {R S T : Bank K} {D E : Storage K}

variable [LT K] [DecidableLT K] {cpu : CPU K}

variable {s s' : Stage K} {mode : Frame K}

variable {v v' v'' : Device K}

variable {code : Layout} {unit : Processor K} {P : List Code} {C : Nat}

def Engine.packed (W : Nat) : Engine K → Prop
  | .plan .. => True
  | .fill _ _ _ U V | .choose _ _ _ U V => AllWords W U.mem ∧ AllWords W V.mem
  | .load _ _ R Q => AllWords W R.mem ∧ AllWords W Q.mem
  | .beginEdit D _ | .done D _ => D.packed W
  | .run mode s => AllWords W s.mem ∧ AllWords W mode.other
  | .transfer R S _ _ _ _ => AllWords W R.mem ∧ AllWords W S.mem

theorem PackedDevice.lower (h : PackedDevice W v) (P : List Code) :
    (v.lower P).packed W := by
  cases v with
  | plan | fill => exact h
  | active s => cases s <;> exact h

end DynamicLIS.Square.RAM
