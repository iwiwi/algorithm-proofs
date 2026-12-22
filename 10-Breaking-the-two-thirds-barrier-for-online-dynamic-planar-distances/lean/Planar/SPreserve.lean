module
public import Planar.SLeaf

@[expose] public section

namespace Planar.RExtension
open Planar.QCircuit Planar.QCircuit.Layout

variable {V D F : Type} {A : Layout V D} {face : D → F} {n h f pad cap : Nat}
   {w : D → Nat} {δ σ : V → V → Nat} {x y : V} {d : D}
   (r : Sign A) (c : A.Code pad cap)
   (G : A.Sphere face n h f)
   (E : A.Distances (c.weight w) δ) (E' : A.Distances ((grow c h r).weight w) σ)

include G E E' in
theorem preserves (u : A.StepTo (c.weight w) δ y d) : A.StepTo ((grow c h r).weight w) σ y d := by
  let M : A.Model face n h f (c.weight w) δ := ⟨G,E,c.canonical w⟩
  have z := step M r u
  unfold path at z
  change field G.darts _ _ _ _ _ _ = _ + field G.darts _ _ _ _ _ _ at z
  apply Int.ofNat_inj.mp
  rw [Int.natCast_add,extended r c w G E E',extended r c w G E E',raised,z,u,Int.natCast_add]
  grind

include G E E' in
theorem field_unchanged (s : Sign A) (x y : V) :
    field G.darts A ((grow c h r).weight w) σ s.val x y =
      field G.darts A (c.weight w) δ s.val x y := by
  let M : A.Model face n h f (c.weight w) δ := ⟨G,E,c.canonical w⟩
  let N : A.Model face n h f ((grow c h r).weight w) σ :=
    ⟨G,E',(grow c h r).canonical w⟩
  let P t := path N s t y ≠ path M s t y
  have q (d) (u : A.StepTo (c.weight w) δ y d) (b : P (A.vertex d)) : P (A.End d) := by
    unfold P at *
    rw [step M s u,step N s (preserves r c G E E' u)] at b
    exact fun e => b (congrArg _ e)
  apply Classical.byContradiction
  intro t
  have z : path N s y y ≠ path M s y y := (E.path (P:=P) (z:=y) (x:=x) q t).2.1
  rw [path,path,N.field_zero,M.field_zero] at z
  contradiction

def remove (pad h z : Nat) := (z + pad*h)/radix pad h

include G E E' in
theorem unlift (x y : V) : remove pad h (σ x y) = δ x y := by
  let M : A.Model face n h f (c.weight w) δ := ⟨G,E,c.canonical w⟩
  have a := limit M r x y
  have l := Int.mul_le_mul_of_nonneg_left a.1 (Int.natCast_nonneg pad)
  have u := Int.mul_le_mul_of_nonneg_left a.2 (Int.natCast_nonneg pad)
  rw [Int.mul_neg] at l
  have t := extended r c w G E E' x y
  change _ = _ + (pad:Int)*path M r x y at t
  have b : (σ x y:Int) + ↑pad*↑h < ↑(δ x y)*(radix pad h:Int) + ↑(radix pad h) := by
    rw [Int.mul_comm (δ x y:Int)]
    have e : 2*(pad:Int)*↑h < (radix pad h:Int) := by
      have u : 2*pad*h < radix pad h := by
        unfold radix
        rw [Nat.mul_add,Nat.mul_one,←Nat.mul_assoc,Nat.mul_comm pad];omega
      exact_mod_cast u
    rw [Int.mul_assoc] at e;omega
  have a : ↑(δ x y)*(radix pad h:Int) ≤ (σ x y:Int) + ↑pad*↑h := by
    rw [Int.mul_comm];omega
  apply Nat.div_eq_of_lt_le
  · exact_mod_cast a
  · rw [Nat.succ_mul]
    exact_mod_cast b

end Planar.RExtension
