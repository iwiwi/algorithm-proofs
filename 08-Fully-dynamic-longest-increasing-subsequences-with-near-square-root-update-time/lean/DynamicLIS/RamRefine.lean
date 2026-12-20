module

public import DynamicLIS.RamStage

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

theorem view_answer (D : Storage K) : (answer D).view=finalize D.view := rfl

theorem view_switch (R S : Bank K) (last : Bool) :
    (switch R S last).view=promote R.view S.view last := by
  cases last <;> rfl

theorem Frame.view_finish (mode : Frame K) (R : Bank K) :
    (mode.finish R).view=mode.view.finish R.view := by
  cases mode with
  | boot Q =>
    rw [finish,view_answer,Storage.view,Blank.view]
    rfl
  | front ed S =>
    rw [finish,Stage.view,Bank.view_launch,Bank.view_edit,Bank.view_cons]
    rfl
  | serve => rfl
  | extend =>
    rw [finish,view_answer,view_switch]
    rfl

theorem view_tick (s : Stage K) : (tick s).view=Dual.tick s.view := by
  cases s with
  | choose n b xs P Q =>
    rw [tick,Stage.view,Dual.tick]
    split
    · rw [Stage.view,Blank.view]
    rfl
  | load b xs R Q =>
    cases xs with
    | nil => rw [Stage.view,tick,Stage.view,Bank.view_launch,Bank.view_cons];rfl
    | cons => rw [tick,Stage.view,Bank.view_cons];rfl
  | beginEdit D ed =>
    rw [Stage.view,tick,Stage.view,Bank.view_launch,Bank.view_edit]
    rfl
  | run mode cpu =>
    rw [tick,Stage.view,Dual.tick]
    split
    · rw [Frame.view_finish,CPU.view_returned]
    rw [Stage.view,CPU.view_step]
  | transfer R S last b src acc =>
    cases src with
    | num | key => rw [Stage.view,tick,Stage.view,Bank.view_launch,Bank.view_packet] <;> first | rfl | simp
    | ptr i =>
      simp only [tick,Stage.view,Dual.tick,Bank.view,Buffer.view_push]
      rfl
  | done => rfl

theorem view_after (s : Stage K) (i : Nat) : (after s i).view=iterate s.view i := by
  induction i generalizing s with
  | zero => rfl
  | succ i ih => rw [after,ih,view_tick,iterate]

theorem after_add (s : Stage K) (t u : Nat) : after s (t+u)=after (after s t) u := by
  induction t generalizing s with
  | zero => rw [Nat.zero_add];rfl
  | succ t ih => simp only [Nat.succ_add,after,ih]

theorem done_view {F : Store K} (he : s.view=finalize F) : ∃ D,s=answer D ∧ D.view=F := by
  cases s with
  | done D len =>
    obtain ⟨he,hl⟩ := Phase.done.inj he
    subst F
    exact ⟨D,by rw [hl];rfl,rfl⟩
  | _ => cases he

end DynamicLIS.Square.RAM
