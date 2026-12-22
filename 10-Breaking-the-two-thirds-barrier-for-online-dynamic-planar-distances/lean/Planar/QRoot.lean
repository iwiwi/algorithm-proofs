module
public import Planar.QUnion

@[expose] public section

namespace Planar.QRoot
open Planar.Target Planar.QCircuit Planar.QCircuit.Layout Planar.QPiece
open Planar.QAugment Planar.QArtificial
open scoped Classical

variable {n m k t d u W fee : Nat} (g : Map n m k) (ok : spherical g)

noncomputable def root : Piece :=
  let G := Classical.choice (sizes g ok)
  let R := beginRegion G (show (plane g ok).Loopless from (simple g ok).1)
    (fun d => (triangular g ok d).1)
  ⟨_,_,_,plane g ok,region g,R,_,_,_,G⟩

theorem corners : (root g ok).marks = 0 :=
  (root g ok).G.darts.zero _ (fun _ h => h)

theorem holes : (root g ok).holes = 0 :=
  (root g ok).G.faces.zero _ (fun _ h => h)

def H (m k : Nat) := 54*(m+k)

def wire (k : Nat) (e : Fin m) := arc k (.mid e)

variable (w : Fin m → Nat)

theorem bounded (small : ∀ e, w e ≤ W) (large : W ≤ fee) :
    Bounded (root g ok) fee (amount k fee w) := by
  intro d
  unfold amount
  cases reverseArc m k d with
  | none => exact Nat.le_refl _
  | some a =>
    cases a with
    | mid e => exact Nat.le_trans (small e) large
    | start | stop => exact Nat.zero_le _

end Planar.QRoot
