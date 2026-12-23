module

public import Diameter.Average.Recovered

@[expose] public section

/-!
# Combining the affine reward, common divisor and subdivision
-/

namespace Diameter.Average

open Planar.QCircuit Planar.Credit Meter

open Analysis Multiple Signed Price

variable {X Y F : Type} {A : Layout X Y} {face : Y → F} {n h f W k M s : Nat}
    {w : Y → Int} {H : Graph X} {δ : X → X → Int} {p : X → Int} {o : X}
    {q : Y → Nat}
variable (S : A.Sphere face n h f) (ok : A.Loopless) (d : Y)
    (b : enough n) (small : W^wider ≤ n) (sparse : h ≤ 6*n)

def scaled (p : X → Int) (s : Nat) (q : Y → Nat) :=
  Divide.compute S ok d b small sparse (Reward.plain s (fun x => -p x)) (shrinkBy q s)

def single (p : X → Int) (q : Y → Nat) :=
  let t := period S.darts q (width n)
  (scaled S ok d b small sparse p t.out q).add (t.work+3)

def fixed (w : Y → Int) (p : X → Int) :=
  let z := recover S ok d b sparse W small w p
  (single S ok d b small sparse p (data S.darts z.out)).add (z.work+5)

variable (r : Realizes H δ) (toward : ∀ x, Shortest H x o (p x))
  (e : Reduction A w H (universal n) n)
  (l : ∀ i, (q i : Int) = onEdge A δ p i)
  (a : ∃ s, 0 < s ∧ Lattice H s ∧ sumOf (trips A δ) S.darts.list ≤ 12*n*W*s)

include b in
theorem cap : Power (base n) (universal n) (4*E) := by
  have := upper b
  have z := (capacious b).toBase
  power_setup z
  unfold universal
  closed_cost

include b in
theorem carry {T : Type} {z : Meter T} {v : Meter (X → Int)}
    (t : Power (base n) z.work (lastBudget+150))
    (g : Profile δ p v.out ∧ Power (base n) v.work (Divide.expansionBudget n W+60)) :
    let y := v.add (z.work+5)
    Profile δ p y.out ∧ Power (base n) y.work (Divide.expansionBudget n W+100) := by
  have := g.2
  refine ⟨g.1,?_⟩
  change Power _ (z.work+5+v.work) _
  have f := (capacious b).toBase
  power_setup f
  unfold Divide.expansionBudget at *
  scale_cases (base n) W <;> closed_cost

include r toward e l

theorem scaled_spec (ub : s ≤ universal n+1) (dvd : ∀ i, s ∣ q i)
    (bound : sumOf (shrinkBy q s) S.darts.list ≤ 12*n*W) :
    let z := scaled S ok d b small sparse p s q
    Profile (fun x y => δ x y+p y-p x) p z.out ∧
      Power (base n) z.work (Divide.expansionBudget n W+30) := by
  let bonus : Reward X := Reward.plain s (fun x => -p x)
  have bounds : bonus.Bounds (base n^(4*E)) := by
    refine Reward.plain_bounds _ _ (Nat.le_trans ub (Nat.succ_le_succ (cap b).out)) (fun x => ?_)
    have v := offset r toward e S.vertices x
    change (-p x).natAbs ≤ _
    rw [Int.natAbs_neg]
    exact Nat.le_trans v (Nat.le_trans (show n*(n*n) ≤ universal n from by
      unfold universal;omega) (cap b).out)
  obtain ⟨D,u⟩ := realizes S (w:=fun i => (shrinkBy q s i : Int))
    (fun i => Int.natCast_nonneg _)
  have shift := exact r (adjusted l dvd) e.sub u
  obtain ⟨ok,c⟩ := Divide.compute_spec S ok d b small sparse u bounds bound
  refine ⟨?_,c⟩
  intro x T
  refine (ok x T).trans ?_
  apply exists_congr
  intro y
  simp only [bonus,Reward.plain_from]
  simp only [Reward.value,Reward.plain,Reward.gain,shift,Int.sub_eq_add_neg]

include a in
theorem single_spec (limited : ∀ i, q i ≤ universal n) :
    let z := single S ok d b small sparse p q
    Profile (fun x y => δ x y+p y-p x) p z.out ∧
      Power (base n) z.work (Divide.expansionBudget n W+60) := by
  obtain ⟨s,pos,lat,bound⟩ := a
  let t := period S.darts q (width n)
  obtain ⟨_,hi,dv,ok₀,c⟩ := period_spec S.darts limited ((capacious b).fits (cap b) (by decide))
  have cmp (i) : q i ≤ trips A δ i := by have := (small_edge r toward A i).2;rw [←l] at this;omega
  have m := within cmp pos (ok₀ _ (multiples r toward lat l)) bound
  have h := scaled_spec S ok d b small sparse r toward e l hi dv m
  refine ⟨h.1,?_⟩
  let y := scaled S ok d b small sparse p t.out q
  have z : Power (base n) y.work (Divide.expansionBudget n W+30) := h.2
  have env := allowed b small sparse
  have := env.darts
  power_setup env.space.toBase
  change Power _ (t.work+3+y.work) _
  apply Power.down _ (Nat.add_le_add_right (Nat.add_le_add_right c 3) _)
  unfold Divide.expansionBudget at *
  scale_cases (base n) W <;> closed_cost

omit l in
include a in
theorem fixed_spec :
    let z := fixed S ok d b small sparse w p
    Profile (fun x y => δ x y+p y-p x) p z.out ∧
      Power (base n) z.work (Divide.expansionBudget n W+100) := by
  let z := recover S ok d b sparse W small w p
  have h := recover_spec S ok d b small sparse r toward e
  have u := single_spec S ok d b small sparse r toward e h.1 a h.2.1
  let y := single S ok d b small sparse p (data S.darts z.out)
  exact carry b (z:=z) (v:=y) h.2.2 u

end Diameter.Average
