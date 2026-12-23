module

public import Diameter.Divide.Expansion

@[expose] public section

/-!
# Average weights in the nonnegative solver
-/

namespace Diameter.Divide

open Planar.QCircuit Planar.Credit Meter

open Analysis Multiple
variable {V D F : Type} {A : Layout V D} {face : D → F} {m w : D → Nat}
    {n h f W z : Nat} {δ : V → V → Int} {r : Reward V}

variable (S : A.Sphere face n h f) (ok : A.Loopless) (d : D)
    (b : enough n) (p : W^wider ≤ n) (sparse : h ≤ 6*n)
    (r : Reward V) (w : D → Nat)

def onChains (I : Index (Cell (cuts w W)) z) : Meter (V → Int) :=
  let u := solveOriginal (r.along (home A)) (.inl d)
    (sphere S ok I) (different ok _) (nonnegative _ w (width W))
    (bounded _ w (width_pos W)) (enlarged b p sparse z)
  ⟨fun x => u.out (.inl x),u.work+6⟩

def compute :=
  let a := enumerate S.darts (cuts w W)
  (onChains S ok d b p sparse r w a.out.ix).add (a.work+5)

variable {w r}

theorem chains_spec (I : Index (Cell (cuts w W)) z) (size : z ≤ limit n W)
    (metric : Realizes (network A (fun i => (w i : Int))) δ)
    (small : r.Bounds (base n ^ (4*E))) :
    let a := onChains S ok d b p sparse r w I
    (∀ x t, t ≤ a.out x ↔ ∃ y, t ≤ (r.fromSource x).value y (δ x y)) ∧
      Power (base n) a.work (expansionBudget n W) := by
  have pos := nonnegative (cuts w W) w (width W)
  let T := sphere S ok I
  let u := solveOriginal (r.along (home A)) (.inl d)
    T (different ok _) pos (bounded _ w (width_pos W)) (enlarged b p sparse z)
  obtain ⟨_,q⟩ := realizes T pos
  obtain ⟨l,t⟩ := solveOriginal_spec (r.along (home A)) (.inl d)
    T (different ok _) pos (bounded _ w (width_pos W)) (enlarged b p sparse z) q
    ((keep_bounds b small z).along _)
  have c : Counts (cuts w W) w (width W) := counts w (width W)
  refine ⟨fun x v => (l (.inl x) v).trans (targets c S.toValid metric q r x v),?_⟩
  have a : Power (base (n+z)) u.work (solverBudget+loss (base (n+z)) (width W)+20) := t
  apply transfer b size
  have e := (enlarged b p sparse z).space.toBase
  power_setup e
  change Power _ (u.work+6) _
  scale_cases (base (n+z)) (width W) <;> closed_cost

theorem compute_spec (metric : Realizes (network A (fun i => (w i : Int))) δ)
    (small : r.Bounds (base n ^ (4*E))) (sum : sumOf w S.darts.list ≤ 12*n*W) :
    let a := compute S ok d b p sparse r w
    (∀ x t, t ≤ a.out x ↔ ∃ y, t ≤ (r.fromSource x).value y (δ x y)) ∧
      Power (base n) a.work (expansionBudget n W+30) := by
  let x := enumerate S.darts (cuts w W)
  have len : x.out.n ≤ limit n W := order _ sum
  obtain ⟨l,t⟩ := chains_spec S ok d b p sparse x.out.ix len metric small
  have extra := (enumerate_spec S.darts (cuts w W)).2
  have cap := (enumerate_spec S.darts (cuts w W)).1
  have env := allowed b p sparse
  have total : Power (base n) (sumOf (cuts w W) S.darts.list) (E+20) := by
    rw [←cap]
    apply Power.down _ len
    have := env.upper
    unfold limit
    power_setup env.space.toBase
    closed_cost
  let u := onChains S ok d b p sparse r w x.out.ix
  have q : Power (base n) u.work (expansionBudget n W) := t
  refine ⟨l,?_⟩
  have := env.darts
  power_setup env.space.toBase
  change Power _ (x.work+5+u.work) _
  apply Power.down _ (Nat.add_le_add_right (Nat.add_le_add_right extra 5) _)
  unfold expansionBudget at *
  scale_cases (base n) W <;> closed_cost

end Diameter.Divide
