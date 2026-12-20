module

public import Interval.BankSearch

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Storage

theorem op_emit_safe (h : Heap τ) (test : Test τ) (n : Nat) (a : Point τ) (b : Point τ) (rest : Commands τ) :
    Entry (τ:=τ) (.emit h test n a b rest) := by
  intro σ ok
  rw [dispatch]
  unfold op_emit
  change Sees σ h at ok
  unfold choose
  apply same
  repeat' split
  all_goals first | exact True.intro | exact And.intro ok ok

theorem op_send_safe (h : Heap τ) (a : Point τ) (n : Nat) (p : Ptr τ) (rest : Commands τ) :
    Entry (τ:=τ) (.send h a n p rest) := by
  intro σ ok
  rw [dispatch]
  unfold op_send
  change Sees σ h at ok
  apply same
  repeat' split
  all_goals first | exact True.intro | exact And.intro ok ok

theorem op_plan_safe (d : Nat) (n : Nat) (xs : Commands τ) :
    Entry (τ:=τ) (.plan d n xs) := by
  intro σ ok
  rw [dispatch]
  unfold op_plan
  apply same
  repeat' split
  all_goals first | exact True.intro | exact And.intro True.intro True.intro

theorem op_compile_safe (h : Heap τ) (s : Sources τ) (copy : Bool) (xs : Batch τ) :
    Entry (τ:=τ) (.compile h s copy xs) := by
  intro σ ok
  rw [dispatch]
  unfold op_compile
  change h = σ.live at ok
  apply same
  exact And.intro True.intro ok

theorem op_repair_safe (h : Heap τ) (w : Params) (x : Point τ) (s : Sources τ) (test : Test τ) (yes : Bool) :
    Entry (τ:=τ) (.repair h w x s test yes) := by
  intro σ ok
  rw [dispatch]
  unfold op_repair
  change h = σ.live at ok
  apply same
  repeat' split
  all_goals first | exact And.intro (seeing ok) ok | exact ok

theorem op_copy_safe (g : Heap τ) (h : Heap τ) (m : Two τ) (base : Ptr τ) :
    Entry (τ:=τ) (.copy g h m base) := by
  intro σ ok
  rw [dispatch]
  unfold op_copy
  change Sees σ g ∧ h = σ.live at ok
  apply same
  repeat' split
  all_goals first | exact And.intro ok.1 ok.2 | exact ok.2

theorem k_choice_safe (h : Heap τ) (test : Test τ) (n : Nat) (a : Point τ) (b : Point τ) (rest : Commands τ) :
    Return (τ:=τ) (.choice h test n a b rest) := by
  intro σ out ok seen
  rw [resume]
  unfold k_choice
  change Sees σ h at ok
  apply same
  repeat' split
  all_goals first | exact True.intro | exact And.intro ok ok

theorem k_emitR_safe (h : Heap τ) (test : Test τ) (n : Nat) (a : Point τ) (k : Point τ) :
    Return (τ:=τ) (.emitR h test n a k) := by
  intro σ out ok seen
  rw [resume]
  unfold k_emitR
  change Sees σ h at ok
  apply same
  exact And.intro ok True.intro

theorem k_emitL_safe (r : Nat) :
    Return (τ:=τ) (.emitL r) := by
  intro σ out ok seen
  rw [resume]
  unfold k_emitL
  apply same
  exact True.intro

theorem k_sendR_safe (h : Heap τ) (a : Point τ) (n : Nat) (p : Ptr τ) :
    Return (τ:=τ) (.sendR h a n p) := by
  intro σ out ok seen
  rw [resume]
  unfold k_sendR
  change Sees σ h at ok
  apply same
  exact And.intro ok True.intro

theorem k_sendL_safe (r : Nat) (d : Nat) :
    Return (τ:=τ) (.sendL r d) := by
  intro σ out ok seen
  rw [resume]
  unfold k_sendL
  apply same
  exact True.intro

theorem k_planL_safe (d : Nat) (n : Nat) :
    Return (τ:=τ) (.planL d n) := by
  intro σ out ok seen
  rw [resume]
  unfold k_planL
  apply same
  exact And.intro True.intro True.intro

theorem k_planR_safe (k : Point τ) (l : Plan τ) (d : Nat) :
    Return (τ:=τ) (.planR k l d) := by
  intro σ out ok seen
  rw [resume]
  unfold k_planR
  apply same
  exact True.intro

theorem k_planned_safe (h : Heap τ) (s : Sources τ) (copy : Bool) (time : Nat) :
    Return (τ:=τ) (.planned h s copy time) := by
  intro σ out ok seen
  rw [resume]
  unfold k_planned
  change h = σ.live at ok
  apply same
  exact And.intro ok True.intro

theorem k_compiled_safe (copy : Bool) (time : Nat) (ticks : Nat) :
    Return (τ:=τ) (.compiled copy time ticks) := by
  intro σ out ok seen
  rw [resume]
  unfold k_compiled
  change out.mem = σ.live at seen
  apply same
  repeat' split
  all_goals exact seen

theorem k_compile_safe (h : Heap τ) (s : Sources τ) (copy : Bool) :
    Return (τ:=τ) (.compile h s copy) := by
  intro σ out ok seen
  rw [resume]
  unfold k_compile
  change h = σ.live at ok
  apply same
  exact ok

end Storage
end Engine
end Interval.Live
