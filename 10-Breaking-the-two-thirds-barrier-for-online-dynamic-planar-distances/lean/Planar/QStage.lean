module
public import Planar.QRefill

@[expose] public section

namespace Planar.QStage
open Planar.QCircuit Planar.QCircuit.Layout Planar.Credit Planar.QQuota
open scoped Classical
variable {U V D F : Type} {n f h m g M H : Nat} {A : Layout V D} {face : D → F}

structure Snapshot (A : Layout V D) (face : D → F) (n h f : Nat) where
  w : D → Nat
  dist : V → V → Nat
  model : A.Model face n h f w dist

structure Raise (p q : Snapshot A face n h f) (d : D) : Prop where
  up : ∀ e, p.w e ≤ q.w e
  fixed : ∀ e, e ≠ d → p.w e = q.w e

end Planar.QStage
