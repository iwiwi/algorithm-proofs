module

public import Diameter.Deploy

@[expose] public section

/-!
# Exceptional costs summed over the entire rim
-/

namespace Diameter.Cuts.Frame.Scene

open Planar.QCircuit Planar.Credit Names Meter

variable {X U : Type} {b m n N l L R Y s A : Nat} {c : Cuts b m} {d : Cuts b n}
  {f : X → Fin b → Int} {w : U → Fin b → Int} {B : Book} {z : Sheets X n}
  (e : Scene X U c d N l)

def rowCost (k P R : Nat) := Growth.base k^56*((1+P)*(1+R))

theorem split (k Y b N T P R slots x y : Nat) :
    prep k Y b N T P R slots (x+y) =
      prep k Y b N T P R slots x + rowCost k P R*y := by
  unfold prep mountCost Inputs.cost rowCost
  rw [Nat.mul_add _ x y]
  omega

def setupCost (k Y b N T P R slots range D A m : Nat) :=
  m+1 + (1+3*m + (prep k Y b N T P R slots ((D+D)*(2*range+1))*m + rowCost k P R*(2*A*N)))

def install [Inhabited X] : Meter (Fin m → Inputs.Search U) :=
  letI : Inhabited (Inputs.Search U) := ⟨fun _ _ _ => ⟨false,1⟩⟩
  let q := Slots.store (Index.fin m) (fun i => e.deploy i)
  ⟨Slots.atKey (Index.fin m) q.out,q.work+2⟩

variable {e} (a : e.Legal B z f w L R Y s)
include a

theorem Legal.exceptional (pos : 0 < e.D) (cap : N ≤ A*e.D) :
    total (fun i => affected e.I f e.D (c.absolute i)) (Index.fin m).list ≤ 2*A*N := by
  apply Nat.le_of_mul_le_mul_left _ pos
  apply Nat.le_trans (packing_bound c e.I f a.data.geo e.D)
  refine Nat.le_trans (Nat.mul_le_mul_right N (Nat.mul_le_mul_left 2 cap)) ?_
  exact Nat.le_of_eq (by ac_rfl)

theorem Legal.installed [Inhabited X] (pos : 0 < e.D) (cap : N ≤ A*e.D) :
    (∀ i, e.Solves i f w (e.install.out i)) ∧ e.install.work ≤
      setupCost e.a.k Y b N e.scale.macroWidth e.scale.names R e.scale.options e.scale.extent e.D A m+2 := by
  constructor
  · intro i
    simp only [install,Slots.load]
    exact (a.deployed i).1
  have z := total_le (Index.fin m).list _ _ fun i _ => (a.deployed i).2
  simp only [split] at z
  rw [total_add,total_const,Index.length,total_scale] at z
  simp only [install,Slots.store,Meter.add_work,array,Index.length,setupCost]
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.le_trans z (Nat.add_le_add_left (Nat.mul_le_mul_left _ (a.exceptional pos cap)) _))
      _) _) _

end Diameter.Cuts.Frame.Scene
