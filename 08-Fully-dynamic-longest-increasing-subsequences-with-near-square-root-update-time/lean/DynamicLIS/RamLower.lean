module

public import DynamicLIS.RamEngine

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

def Stage.lower (P : List Code) : Stage K → Engine K
  | .choose n b xs U V => .choose n b xs U V
  | .load b xs R Q => .load b xs R Q
  | .beginEdit D ed => .beginEdit D ed
  | .run mode cpu => .run mode (cpu.numeric P)
  | .transfer R S last b r w => .transfer R S last b r w
  | .done D result => .done D result

def Device.lower (P : List Code) : Device K → Engine K
  | .plan n xs p k => .plan n xs p k
  | .fill n xs t U V => .fill n xs t U V
  | .active s => s.lower P

theorem Device.lower_complete (v : Device K) (P : List Code) :
    (v.lower P).complete=v.complete := by
  cases v with
  | active s => cases s <;> rfl
  | _ => rfl

theorem lower_dispatch (P : List Code) (mode : Frame K) (R : Bank K) :
    Engine.dispatch (link P) mode R=(mode.finish R).lower P := by cases mode <;> rfl

theorem Stage.lower_tick_aux
    (h : ∀ mode cpu,s=.run mode cpu → Machine.Valid W P cpu.view) :
    (s.lower P).step (link P)=(tick s).lower P := by
  cases s with
  | choose n b xs U V =>
    rw [lower,Engine.step,tick]
    split <;> rfl
  | load b xs R Q => cases xs <;> rfl
  | beginEdit => rfl
  | run mode cpu =>
    rw [lower,Engine.step,CPU.halt_iff,CPU.return_same,tick]
    split
    · exact lower_dispatch _ _ _
    · exact congrArg (Engine.run mode) (CPU.numeric_step (h mode cpu rfl))
  | transfer R S last b src acc => cases src <;> rfl
  | done => rfl

theorem Stage.lower_tick (h : Valid lo n b s) :
    (s.lower program).step (link program)=(tick s).lower program := by
  apply Stage.lower_tick_aux (W:=limit b)
  intro mode cpu he
  subst s
  exact h.safe.2

theorem Ready.lower_step (h : Ready n b v) :
    (v.lower program).step (link program)=v.step.lower program := by
  cases v with
  | plan =>
    rw [Device.lower,Engine.step,Device.step]
    split <;> rfl
  | fill n xs t U V => cases t <;> rfl
  | active => exact Stage.lower_tick (lo:=arena n) (n:=n) (b:=b) h

theorem Trail.lower (h : Trail n b v t v') (hi : i≤t) :
    (v.lower program).runFor (link program) i=(v.exec i).lower program := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Engine.runFor_add,Device.exec_add,ih (by omega),Engine.runFor,Engine.runFor,
      (h.before i hi).2.lower_step]
    rfl

end DynamicLIS.Square.RAM
