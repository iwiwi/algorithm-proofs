module

public import DynamicLIS.Detect

@[expose] public section

/-! Logical replay of the patience sorting update. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace DynamicLIS
variable {α : Type} [LT α] [LE α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
    [DecidableLT α] [DecidableLE α]

def feed : List α → List α → Paid (List α)
  | t, [] => .unit t
  | t, x::w => (feed (push t x) w).map id

@[simp] theorem feed_val (t w : List α) : (feed t w).val = run t w := by
  induction w generalizing t with
  | nil => rfl
  | cons x w ih => exact ih _

@[simp] theorem feed_work (t w : List α) : (feed t w).work = w.length + 1 := by
  induction w generalizing t with
  | nil => rfl
  | cons x w ih => simp [feed,Paid.map,ih]

end DynamicLIS
