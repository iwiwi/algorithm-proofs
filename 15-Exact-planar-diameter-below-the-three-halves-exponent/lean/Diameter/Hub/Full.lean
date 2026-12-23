module

public import Diameter.Hub.Vectors

@[expose] public section

/-!
# Adding the cost of two preliminary computations
-/

namespace Diameter.Hub

open Planar.QCircuit Planar.Credit Meter

open Analysis Multiple Signed Price Average

variable {n : Nat} (z : enough n) {G : Graph (Fin n)}
include z

theorem attach {i j k x y l : Nat} {v : Meter (Int × List Int)}
    (cx : Power (base n) x i) (cy : Power (base n) y j)
    (m : IsReport G v.out.1 v.out.2 ∧ Power (base n) v.work k)
    (gap : max (max i j+1) 1 + 3 ≤ l ∧ k+1 ≤ l) :
    let a := v.add (x+y+11)
    IsReport G a.out.1 a.out.2 ∧ Power (base n) a.work l := by
  have g := (capacious z).toBase
  have u := (cx.add cy g.two).add (Power.cap (Nat.le_trans (by decide : 11 ≤ 1152921504606846976)
    g.big)) g.two
  refine ⟨m.1,?_⟩
  rw [Meter.add_work]
  exact (u.add m.2 g.two).lift g.two (by omega)

end Diameter.Hub
