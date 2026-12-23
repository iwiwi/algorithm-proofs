module

public import Diameter.Phase.Merge

@[expose] public section

/-!
# The coarse pass and the five colored passes
-/

namespace Diameter.Phase

open Planar.QCircuit Planar.Credit Meter

open Analysis Multiple Signed Price Average

variable {X Y F : Type} {A : Layout X Y} {face : Y → F} {n h f W : Nat}
    {P b : Int} {δ K L : X → X → Int} {p : X → Int} {u v : Y → Nat}

def batch (n : Nat) (P b : Int) (H : X → Int) (a : Nat → Meter (X → Int)) :
    Meter (X → Int) :=
  let v₀ := a 0
  let v₁ := a 1
  let v₂ := a 2
  let v₃ := a 3
  let v₄ := a 4
  ⟨five n P b H v₀.out v₁.out v₂.out v₃.out v₄.out,
    v₀.work+v₁.work+v₂.work+v₃.work+v₄.work+14⟩

structure Ready (A : Layout X Y) {h : Nat} (I : Index Y h) (n W : Nat)
    (u : Y → Nat) (Z : X → X → Int) : Prop where
  metric : Realizes (reduced A u) Z
  direct : ∀ i, (u i : Int) = Z (A.End i) (A.vertex i)
  limit : ∀ i, u i ≤ allowance n
  cost : light I u n W

variable (S : A.Sphere face n h f) (ok : A.Loopless) (d : Y)
    (z : enough n) (small : W^wider ≤ n) (sparse : h ≤ 6*n)

def table (P b : Int) (p : X → Int) (u v : Y → Nat) :=
  let first := optimize S ok d z small sparse u (Reward.units (fun y => -p y))
  let rows := fun j => optimize S ok d z small sparse v (colored n P b p first.out j)
  (batch n P b first.out rows).add (first.work+5)

include z in
theorem cost6 (a : Meter (X → Int)) (g : Nat → Meter (X → Int))
    (ca : Power (base n) a.work (Divide.expansionBudget n W+60))
    (cg : ∀ j, Power (base n) (g j).work (Divide.expansionBudget n W+60)) :
    Power (base n) ((batch n P b a.out g).add (a.work+5)).work (Divide.expansionBudget n W+80) := by
  have s := (capacious z).toBase
  have := cg 0
  have := cg 1
  have := cg 2
  have := cg 3
  have := cg 4
  power_setup s
  rw [Meter.add_work]
  unfold batch
  dsimp only
  unfold Divide.expansionBudget at *
  scale_cases (base n) W <;> closed_cost

theorem table_spec (t : Aligned δ p P b K L) (g : Range δ p n P)
    (i : Ready A S.darts n W u (rough P K)) (j : Ready A S.darts n W v (short b K L)) :
    let a := table S ok d z small sparse P b p u v
    Profile (slack δ p) p a.out ∧ Power (base n) a.work (Divide.expansionBudget n W+80) := by
  let r := Reward.units (fun y => -p y)
  let first := optimize S ok d z small sparse u r
  let rows := fun w => optimize S ok d z small sparse v (colored n P b p first.out w)
  have e : r.Bounds (allowance n) := by
    apply Reward.unit_bounds
    intro x
    rw [Int.natAbs_neg]
    exact Nat.le_trans (g.price x) (by unfold allowance;omega)
  obtain ⟨l,m⟩ := optimize_spec S ok d z small sparse i.metric i.direct i.limit i.cost e
  have co : Profile (rough P K) p first.out := by
    intro x b
    refine (l x b).trans (exists_congr (fun y => ?_))
    simp [r,Reward.units,Reward.plain,Reward.discount,Int.sub_eq_add_neg]
  have all (w : Nat) : Maxima (short b K L) (colored n P b p first.out w) (rows w).out ∧
      Power (base n) (rows w).work (Divide.expansionBudget n W+60) :=
    optimize_spec S ok d z small sparse j.metric j.direct j.limit j.cost (colored_bounds t g _ _)
  exact ⟨assemble (v:=fun w => (rows w).out) t g co (fun w _ => (all w).1),
    cost6 (P:=P) (b:=b) z first rows m (fun w => (all w).2)⟩

end Diameter.Phase
