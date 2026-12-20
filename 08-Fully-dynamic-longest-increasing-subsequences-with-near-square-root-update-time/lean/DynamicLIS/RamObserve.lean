module

public import DynamicLIS.RamLinker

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

/-- A fuel-limited observer used by the native regression harness.
The tests start on zeroed arrays, after the setup loop. -/
def Engine.timed (code : Layout) (s : Engine K) (ticks : Nat) : Nat → Option (Storage K × Nat × Nat)
  | 0 => none
  | fuel+1 =>
    match s with
    | .done D result => some (D,result,ticks)
    | _ => timed code (s.step code) (ticks+1) fuel

theorem Engine.more {g : Engine K} (ha : g.complete=false) :
    g.timed code k (u+1)=(g.step code).timed code (k+1) u := by
  cases g <;> first | rfl | cases ha

theorem Run.numeric_timed (h : Run lo n b s t D) (hu : t<u) (clock : Nat) :
    (s.lower program).timed (link program) clock u=some (D,D.report,clock+t) := by
  induction t generalizing s clock u with
  | zero =>
    have he : s=answer D := h.result
    subst s
    cases u with
    | zero => omega
    | succ => rfl
  | succ t ih =>
    cases u with
    | zero => omega
    | succ u =>
      have ha : s.view.complete=false := h.first 0 (by omega)
      have hg : (s.lower program).complete=false :=
        ((Device.active s).lower_complete program).trans ((Device.active_complete s).trans ha)
      have hv : Valid lo n b s := h.valid 0 (Nat.zero_le _)
      rw [Engine.more hg,Stage.lower_tick hv,show clock+(t+1)=clock+1+t by omega]
      exact ih h.tail (by omega) _

theorem Run.fast_timed (h : Run lo n b s t D) (hu : t<u) :
    (s.lower program).timed (fastLink program) 0 u=some (D,D.report,t) := by
  rw [fastLink_eq,h.numeric_timed hu,Nat.zero_add]

end DynamicLIS.Square.RAM
