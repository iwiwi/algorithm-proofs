module
public import Planar.QSearch

@[expose] public section
namespace Planar.QRepair
open Planar.QSearch

variable {V E I : Type} {G : Graph V E} {w : E → Nat}

def direct (G : Graph V E) (w : E → Nat) (es : List E) :=
  es.map fun e => Link.mk (G.tail e) (G.head e) (w e)

theorem direct_ok (es : List E) (all : ∀ e, e ∈ es) :
    Presents G w (direct G w es) := by
  intro a
  simp [direct,all,eq_comm]

end Planar.QRepair
