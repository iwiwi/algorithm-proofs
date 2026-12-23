module

public import Diameter.PadSupport

@[expose] public section

/-!
# Cost of padding and the resulting environment

The linear incidence bound allows parallel darts. The final
specialization will derive this bound for a simple support.
-/

namespace Diameter.Analysis

open Planar.QCircuit Padding

variable {V D F : Type} {A : Layout V D} {face : D → F} {w : D → Int}
  {W n h f B k : Nat}

structure Original (B k W n h : Nat) : Prop where
  space : Space B k
  weight : Power B W weightPower
  lower : B^E ≤ n
  upper : Power B n (E+1)
  sparse : h ≤ 6*n

namespace Original

variable (e : Original B k W n h) (S : A.Sphere face n h f) (ok : A.Loopless)
  (d : D) (lo : ∀ d, 0 ≤ w d) (hi : ∀ d, w d ≤ (W : Int))

include e

theorem darts : Power B h (E+10) := by
  power_setup e.space.toBase
  have := e.upper
  apply Power.down _ e.sparse
  closed_cost

theorem grid : Power B (Record.grid h k) (E+100) := by
  power_setup e.space.toBase
  have := e.darts
  unfold Record.grid
  closed_cost

include S

theorem pad : Padded.space h f k := by
  power_setup e.space.toBase
  have := e.darts
  have := e.darts.down (numbers S).2
  have := e.grid
  unfold Padded.space
  apply Nat.le_of_lt
  apply e.space.fits (i:=2*E) _ (by decide)
  closed_cost

theorem padding :
    let q := Padded.make S ok d lo hi (e.pad S)
    Environment B k W q.out.n q.out.h q.out.f n ∧ B^E ≤ q.out.h ∧
      Power B q.work (E+300) := by
  let q := Padded.make S ok d lo hi (e.pad S)
  obtain ⟨u,v,x,c⟩ := Padded.spec S ok d lo hi (e.pad S)
  have inc := included q.out S.vertices
  have pos : 0 < h := Nat.lt_of_le_of_lt (Nat.zero_le _) (S.darts.key d).isLt
  power_setup e.space.toBase
  have := e.darts
  have := e.darts.down (numbers S).2
  have := e.grid
  have := e.upper
  refine ⟨⟨e.space,e.weight,⟨?_⟩,inc⟩,
    Nat.le_trans e.lower (Nat.le_trans inc (numbers q.out.S).1),?_⟩
  · apply Power.down _ (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add u v) x) 1)
    closed_cost
  apply Power.down _ (Nat.le_trans c (Padded.linear pos (Nat.le_refl _) (numbers S).2))
  closed_cost

end Original
end Diameter.Analysis
