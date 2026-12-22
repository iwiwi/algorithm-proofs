module
public import Planar.RScan

@[expose] public section

namespace Planar.RTrace
open Planar.QCircuit Planar.QCircuit.Layout Planar.QPiece Planar.Credit
open scoped Classical

variable {V E : Type} {L : List V} {P : V → Bool}

theorem flatten_len (l : List V) (f : V → List E) :
    (l.flatMap f).length = total (fun v => (f v).length) l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [total,ih]

end Planar.RTrace
