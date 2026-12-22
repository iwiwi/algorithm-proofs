module
public import Planar.QRimRows
public import Planar.QLens

@[expose] public section

namespace Planar.QPiece.Division
open Planar.QFast Planar.QCircuit Planar.QCircuit.Layout Planar.Credit
open scoped Classical

variable {p : Piece} (C : Division p) {pad cap fee L H : Nat} (S A : p.V → Prop)
    (c : p.A.Code pad cap) (w : p.D → Nat)

def targets (i : C.I) (x : C.V i) := C.showAt S i x ∧ A ((C.atChild i).v x)
end Planar.QPiece.Division
