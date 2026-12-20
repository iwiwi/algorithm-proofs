module

public import Coord.Double

/-! # Exhaustiveness in both presentations -/
@[expose] public section
namespace Coordinated
open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplinePotential Cells

namespace Script
variable {R : Nat}

theorem active (v : Fin R) (a b : Code R)
    (ha : a ≠ .null) (hb : b ≠ .null) (hn : a ≠ .done ∨ b ≠ .done) :
    ∃ o, Script v (a.flip o) (b.flip o) := by
  cases a <;> cases b <;> try contradiction
  case free.free => exact ⟨false,FF v⟩
  case free.pair j => cases j <;> first | exact ⟨false,(PF v).swap⟩ | exact ⟨true,(PF v).swap⟩
  case free.done => exact ⟨false,FZ v⟩
  case free.due j t =>
    cases j <;> first | exact ⟨false,(highF v t).swap⟩ | exact ⟨true,(highF v t).swap⟩
  case pair.free i => cases i <;> first | exact ⟨false,PF v⟩ | exact ⟨true,PF v⟩
  case pair.pair i j =>
    cases i <;> cases j
    · exact ⟨false,PP v⟩
    · exact ⟨false,pairs v⟩
    · exact ⟨true,pairs v⟩
    · exact ⟨true,PP v⟩
  case pair.done i => cases i <;> first | exact ⟨false,PZ v⟩ | exact ⟨true,PZ v⟩
  case pair.due i j t =>
    cases i <;> cases j
    · exact ⟨false,(highL v t).swap⟩
    · exact ⟨true,(highU v t).swap⟩
    · exact ⟨false,(highU v t).swap⟩
    · exact ⟨true,(highL v t).swap⟩
  case done.free => exact ⟨false,(FZ v).swap⟩
  case done.pair i => cases i <;> first | exact ⟨false,(PZ v).swap⟩ | exact ⟨true,(PZ v).swap⟩
  case done.done => simp at hn
  case done.due j t =>
    cases j <;> first | exact ⟨false,(highZ v t).swap⟩ | exact ⟨true,(highZ v t).swap⟩
  case due.free i t =>
    cases i <;> first | exact ⟨false,highF v t⟩ | exact ⟨true,highF v t⟩
  case due.pair i t j =>
    cases i <;> cases j
    · exact ⟨false,highL v t⟩
    · exact ⟨false,highU v t⟩
    · exact ⟨true,highU v t⟩
    · exact ⟨true,highL v t⟩
  case due.done i t =>
    cases i <;> first | exact ⟨false,highZ v t⟩ | exact ⟨true,highZ v t⟩
  case due.due i t j u =>
    cases i <;> cases j
    · exact ⟨false,both v t u⟩
    · exact ⟨false,opposite v t u⟩
    · exact ⟨true,opposite v t u⟩
    · exact ⟨true,both v t u⟩

end Script
end Coordinated
