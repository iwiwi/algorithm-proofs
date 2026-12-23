module

public import Convolution.Semantics

@[expose] public section
set_option autoImplicit false

namespace MSSC
variable {p : Program} {x y z : Datum} {a b : Nat}

theorem Run.weaken (h : Time p x y a) (he : a ≤ b) : Time p x y b := by
  cases h with
  | atom op h => exact .atom op (Nat.le_trans h he)
  | pair f g h => exact .pair f g (Nat.le_trans h he)
  | seq f g h => exact .seq f g (Nat.le_trans h he)
  | yes f h => exact .yes f (Nat.le_trans h he)
  | no f h => exact .no f (Nat.le_trans h he)
  | empty h => exact .empty (Nat.le_trans h he)
  | each f g h => exact .each f g (Nat.le_trans h he)
  | zero h => exact .zero (Nat.le_trans h he)
  | loop f g h => exact .loop f g (Nat.le_trans h he)
  | tree f g w h => exact .tree f g w (Nat.le_trans h he)
  | nil h => exact .nil (Nat.le_trans h he)
  | forest f g h => exact .forest f g (Nat.le_trans h he)

/-- Work bounds the depth needed by the reference evaluator. -/
theorem Run.computes (h : Time p x y a) (he : a ≤ b) : execute b p x = some y := by
  induction h generalizing b with
  | atom _ _ | empty _ | zero _ | nil _ => cases b <;> first | rfl | (simp only [Meter.bill,Meter.link] at *; omega)
  | yes _ _ ih | no _ _ ih =>
    cases b with
    | zero => simp only [Meter.link] at *; omega
    | succ f => exact ih (by simp only [Meter.link] at *; omega)
  | pair _ _ _ ih ig | seq _ _ _ ih ig | each _ _ _ ih ig | loop _ _ _ ih ig | forest _ _ _ ih ig =>
    cases b with
    | zero => (simp only [Meter.link,Meter.counter,bits] at *) <;> omega
    | succ f =>
      simp [execute,ih (b := f) (by (simp only [Meter.link,Meter.counter,bits] at *); omega),
        ig (b := f) (by (simp only [Meter.link,Meter.counter,bits] at *); omega)]
  | tree _ _ _ _ ih ig iw =>
    cases b with
    | zero => simp only [Meter.link] at *; omega
    | succ f =>
      simp only [Meter.link] at *
      rw [execute,ih (b := f) (by omega)]
      simp [ig (b := f) (by omega),iw (b := f) (by omega)]

theorem Run.unique (h : Time p x y a) (g : Time p x z b) : y = z := by
  exact Option.some.inj ((h.computes (Nat.le_max_left a b)).symm.trans
    (g.computes (Nat.le_max_right a b)))

end MSSC
