module

public import Inv.Machine

@[expose] public section
namespace Inv.RAM

/-- A division-free expression contains neither quotient nor remainder,
including in its read addresses. -/
def E.plain : E → Prop
  | .lit _ | .reg _ => True
  | .read _ i => i.plain
  | .bin .div _ _ | .bin .rem _ _ => False
  | .bin _ x y => x.plain ∧ y.plain

/-- This checks all instructions, both arms of every conditional and all
loop bounds, without using any assumption about the input. -/
def Code.plain : Code → Prop
  | .skip => True
  | .store _ i x => i.plain ∧ x.plain
  | .seq p q => p.plain ∧ q.plain
  | .bind _ e p | .repeat _ e p => e.plain ∧ p.plain
  | .branch e p q => e.plain ∧ p.plain ∧ q.plain

/-- Expressions with just addition, truncated subtraction, comparison,
left and right shifts, and memory reads. -/
def E.addShift : E → Prop
  | .lit _ | .reg _ => True
  | .read _ i => i.addShift
  | .bin .mul _ _ | .bin .div _ _ | .bin .rem _ _ => False
  | .bin _ x y => x.addShift ∧ y.addShift

def Code.addShift : Code → Prop
  | .skip => True
  | .store _ i x => i.addShift ∧ x.addShift
  | .seq p q => p.addShift ∧ q.addShift
  | .bind _ e p | .repeat _ e p => e.addShift ∧ p.addShift
  | .branch e p q => e.addShift ∧ p.addShift ∧ q.addShift

end Inv.RAM
