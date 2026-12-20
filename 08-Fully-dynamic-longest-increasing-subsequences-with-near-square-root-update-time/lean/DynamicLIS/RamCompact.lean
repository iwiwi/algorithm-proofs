module

public import DynamicLIS.RamTheorem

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

theorem Run.session (h : Run lo n b s t D) : Session n b s.view t D.view := by
  constructor
  · constructor
    · rw [← view_after,h.result,view_answer]
    intro i hi
    rw [← view_after]
    exact ⟨h.first i hi,(h.valid i (Nat.le_of_lt hi)).safe⟩
  · intro i hi
    rw [←view_after]
    exact (h.valid i hi).safe
  intro i hi
  rw [←view_after]
  exact (h.valid i hi).activeSpace

/-- The same execution, replies and timing on two array backings.
The test harness may start with shorter arrays, or none at all. -/
theorem Run.mirror (h : Run lo n b s t D) (he : s'.view=s.view)
    (hm : Reserved hi (arena n) s') :
    ∃ E,Run hi n b s' t E ∧ E.view=D.view ∧ E.report=D.report ∧
      ∀ j,(after s' j).view=(after s j).view := by
  have hj := h.session
  rw [←he] at hj
  obtain ⟨E,hg,hv⟩ := refine_session hj hm
  exact ⟨E,hg,hv,congrArg Store.report hv,fun j => by rw [view_after,view_after,he]⟩

def runTimed (s : Stage K) (ticks : Nat) : Nat → Option (Storage K × Nat × Nat)
  | 0 => none
  | fuel+1 =>
    match s with
    | .done D result => some (D,result,ticks)
    | _ => runTimed (tick s) (ticks+1) fuel

theorem Run.tail (h : Run lo n b s (t+1) D) : Run lo n b (tick s) t D :=
  ⟨h.result,fun i hi => h.first (i+1) (by omega),fun i hi => h.valid (i+1) (by omega)⟩

theorem Run.timed (h : Run lo n b s t D) (hu : t<u) (startTime : Nat) :
    runTimed s startTime u=some (D,D.report,startTime+t) := by
  induction t generalizing s startTime u with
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
      have hj := ih h.tail (by omega : t<u) (startTime+1)
      rw [show startTime+(t+1)=startTime+1+t by omega]
      cases s <;> first | exact hj | cases ha

end DynamicLIS.Square.RAM
