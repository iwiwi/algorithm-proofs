module

public import Diameter.Phase.Metric

@[expose] public section

/-!
# Extracting a divisor for each metric independently

This subroutine optimizes arbitrary integer target rewards with
source-specific label requests and one mismatch penalty.
-/

namespace Diameter.Phase

open Planar.QCircuit Planar.Credit Meter

open Analysis Multiple Signed Price Average

variable {X Y F : Type} {A : Layout X Y} {face : Y → F} {n h f W : Nat}
    {q : Y → Nat} {Z : X → X → Int} {r : Reward X}

def size (n : Nat) := n*(n*n)
def allowance (n : Nat) := 16*size n+3

def rescale (r : Reward X) (s : Nat) : Reward X :=
  ⟨s,r.extra,r.label,r.wanted,r.penalty⟩

def light (I : Index Y h) (q : Y → Nat) (n W : Nat) :=
  ∃ s, 0 < s ∧ (∀ i, s ∣ q i) ∧ sumOf q I.list ≤ 12*n*W*s

def Maxima (Z : X → X → Int) (r : Reward X) (a : X → Int) :=
  ∀ x t, t ≤ a x ↔ ∃ y, t ≤ Z x y + r.extra y - r.discount (r.wanted x) y

variable (S : A.Sphere face n h f) (ok : A.Loopless) (d : Y)
    (z : enough n) (small : W^wider ≤ n) (sparse : h ≤ 6*n)

def optimize (q : Y → Nat) (r : Reward X) : Meter (X → Int) :=
  let g := period S.darts q (width n)
  (Divide.compute S ok d z small sparse (rescale r g.out)
    (shrinkBy q g.out)).add (g.work+7)

include z in
theorem room : Power (base n) (allowance n) (4*E) := by
  have := upper z
  have g := (capacious z).toBase
  power_setup g
  unfold allowance size
  closed_cost

theorem optimize_spec (metric : Realizes (reduced A q) Z)
    (direct : ∀ i, (q i : Int) = Z (A.End i) (A.vertex i))
    (limit : ∀ i, q i ≤ allowance n) (cost : light S.darts q n W)
    (bounds : r.Bounds (allowance n)) :
    let a := optimize S ok d z small sparse q r
    Maxima Z r a.out ∧ Power (base n) a.work (Divide.expansionBudget n W+60) := by
  let g := period S.darts q (width n)
  obtain ⟨s,pos,m,b⟩ := cost
  obtain ⟨_,hi,dv,v,c⟩ := period_spec S.darts limit ((capacious z).fits (room z) (by decide))
  have l := within (fun i => Nat.le_refl (q i)) pos (v s m) b
  have u : (rescale r g.out).Bounds (allowance n) :=
    ⟨hi,bounds.extra,bounds.reduced,bounds.label⟩
  obtain ⟨D,t⟩ := realizes S (w:=fun i => (shrinkBy q g.out i : Int))
    (fun i => Int.natCast_nonneg _)
  have match0 (i) : (q i : Int) = onEdge A Z (fun _ => 0) i := by
    rw [onEdge,direct,Int.add_zero,Int.sub_zero]
  have shift := Average.exact metric (adjusted match0 dv) (fun _ _ _ v => v) t
  obtain ⟨a,j⟩ := Divide.compute_spec S ok d z small sparse t (u.more (room z).out) l
  refine ⟨?_,?_⟩
  · intro x T
    refine (a x T).trans ?_
    apply exists_congr
    intro y
    rw [Reward.fromSource,Reward.at_value]
    change (T ≤ (g.out : Int)*D x y + r.extra y - r.discount (r.wanted x) y) ↔ _
    have e : (g.out : Int)*D x y = Z x y := by
      simpa only [Int.add_zero,Int.sub_zero] using shift x y
    rw [e]
  let y := Divide.compute S ok d z small sparse (rescale r g.out) (shrinkBy q g.out)
  have h : Power (base n) y.work (Divide.expansionBudget n W+30) := j
  have env := allowed z small sparse
  have := env.darts
  power_setup env.space.toBase
  change Power _ (g.work+7+y.work) _
  apply Power.down _ (Nat.add_le_add_right (Nat.add_le_add_right c 7) _)
  unfold Divide.expansionBudget at *
  scale_cases (base n) W <;> closed_cost

end Diameter.Phase
