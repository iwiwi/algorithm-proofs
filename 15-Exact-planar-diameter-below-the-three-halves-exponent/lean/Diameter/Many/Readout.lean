module

public import Diameter.Many.Induction

@[expose] public section

/-!
# Reading all maxima without a label restriction
-/

namespace Diameter.Many

open Planar.QCircuit Hub

variable {X : Type} {n L C : Nat} {I : Index X n}
    {get : Service} {Z : X → X → Int} {ws : List Layer}

theorem lower_bound (v : Valid I L ws) (r : ∀ x y, -(L : Int) ≤ Z x y)
    (x y : X) : -2*(L : Int) ≤ lower I Z ws x y := by
  induction ws with
  | nil =>
    have := r x y
    rw [lower];omega
  | cons w ws ih =>
    have a := (v w (List.mem_cons_self ..)).1 x
    have b := (v w (List.mem_cons_self ..)).2 y
    have := ih (fun u h => v u (List.mem_cons_of_mem _ h))
    rw [lower,cap]
    omega

theorem initial (I : Index X n) : legalTags I ((zeros I).out,(zeros I).out) := by
  simp [legalTags,zeros,fill]

theorem solve_spec (oracle : ∀ t, legalTags I t →
      Answers I t L Z (get t).out ∧ (get t).work ≤ C)
    (v : Valid I L ws) (r : ∀ x y, -(L : Int) ≤ Z x y) :
    let a := solve I L get ws
    (∀ x d, d ≤ Slots.atKey I a.out x ↔ ∃ y, d ≤ lower I Z ws x y) ∧
      a.work ≤ 2+5*n+span n L C ws.length+6 := by
  have h := drive_spec oracle (1+(height L+1)*ws.length) ws _ (height L) (zeros I).out
    (Nat.le_of_eq (full_fuel L ws)) v (initial I)
  have f := full v h.1
  refine ⟨?_,?_⟩
  · intro x d
    have u := f x (max d (-2*L)) (Int.le_max_right ..)
    simp only [accepts,zeros,fill,Slots.load,true_and] at u
    have e (y) := lower_bound v r x y
    constructor
    · intro p
      by_cases a : -2*(L : Int) ≤ d
      · rw [Int.max_eq_left a] at u;exact u.mp p
      exact ⟨x,by have := e x;omega⟩
    rintro ⟨y,m⟩
    exact Int.le_trans (Int.le_max_left ..) (u.mpr ⟨y,by have := e y;omega⟩)
  have c := Nat.le_trans h.2 (Nat.le_trans (Nat.le_add_right ..) (call_cost n L C ws))
  exact Nat.add_le_add_right (Nat.add_le_add (fill_cost I _) c) 6

end Diameter.Many
