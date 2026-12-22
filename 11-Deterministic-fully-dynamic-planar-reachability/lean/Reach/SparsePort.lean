module
public import Reach.QuotientList

@[expose] public section

/-! Compilation of the binary order labels. Both lists have one uniform implementation even when the value is zero. -/
namespace Reach.Compare
open Alg Word
variable {x y z w i j k m n : Nat} {I X Y Z : Type} {Γ : Env I} {a b : I → Nat}

def pickLow (z : Port) : List Port :=
  if z.1 = 0 then [(z.2,0)] else if z.1%2 = 0 then [(z.2,z.1/2+1)] else []

def pickHigh (z : Port) : List Port :=
  if z.1 = 0 then [] else (z.2,0)::(if z.1%2 = 1 then [(z.2,z.1/2+1)] else [])

theorem low_list (x i : Nat) : ((levels x).zipIdx i).flatMap pickLow = low i x := by
  induction x using Nat.strongRecOn generalizing i with
  | ind x ih =>
    rw [low,levels,halves]
    by_cases e : x=0
    · simp [e,pickLow]
    simp only [ite_eq_right e,List.cons_append,List.zipIdx_cons,List.flatMap_cons]
    rw [show halves (x/2) ++ [0] = levels (x/2) from rfl,ih _ (by omega)]
    simp [pickLow,e]

theorem high_list (x i : Nat) : ((levels x).zipIdx i).flatMap pickHigh = high i x := by
  induction x using Nat.strongRecOn generalizing i with
  | ind x ih =>
    rw [high,levels,halves]
    by_cases e : x=0
    · simp [e,pickHigh]
    simp only [ite_eq_right e,List.cons_append,List.zipIdx_cons,List.flatMap_cons]
    rw [show halves (x/2) ++ [0] = levels (x/2) from rfl,ih _ (by omega)]
    simp [pickHigh,e]

theorem pick_low : Sparse pickLow := by
  intro I Γ a q
  have x := (q.second.pair ((q.first.div (constant _ 2)).succ)).cons (empty _)
  have y := (q.second.pair (constant _ 0)).cons (empty _)
  have u := (q.first.eqNat (constant _ 0)).ifTrue y
    (((q.first.mod (constant _ 2)).eqNat (constant _ 0)).ifTrue x (empty _))
  exact ⟨u.congr (by intro i; simp [pickLow]),(tinyConst Γ 1).ofLe
    (by intro i; unfold pickLow; split <;> first | exact Nat.le_refl _ | split <;> simp)⟩

theorem pick_high : Sparse pickHigh := by
  intro I Γ a q
  have x := (q.second.pair ((q.first.div (constant _ 2)).succ)).cons (empty _)
  have y := (q.second.pair (constant _ 0)).cons (q.first.parity.ifTrue x (empty _))
  have u := (q.first.eqNat (constant _ 0)).ifTrue (empty _) y
  exact ⟨u.congr (by intro i; simp [pickHigh]),(tinyConst Γ 2).ofLe
    (by intro i; unfold pickHigh; split <;> simp <;> split <;> simp)⟩

theorem ports_low : Sparse (low 0) := by
  have eq : low 0 = fun x => ((levels x).zipIdx).flatMap pickLow := funext fun x => (low_list x 0).symm
  rw [eq]
  intro I Γ a q; exact (fast_levels q).zipIdx.flatMap pick_low

theorem ports_high : Sparse (high 0) := by
  have eq : high 0 = fun x => ((levels x).zipIdx).flatMap pickHigh := funext fun x => (high_list x 0).symm
  rw [eq]
  intro I Γ a q; exact (fast_levels q).zipIdx.flatMap pick_high

end Reach.Compare
