module

public import DynamicLIS.RamLayout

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

theorem Engine.runFor_add (k : Layout) (s : Engine K) (t u : Nat) :
    s.runFor k (t+u)=(s.runFor k t).runFor k u := by
  induction t generalizing s with
  | zero => rw [Nat.zero_add];rfl
  | succ t ih => simp only [Nat.succ_add,runFor,ih]

end DynamicLIS.Square.RAM
