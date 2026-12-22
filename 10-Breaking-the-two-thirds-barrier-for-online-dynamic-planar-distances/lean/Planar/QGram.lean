module
public import Planar.QBlock

@[expose] public section

namespace Planar.QOrder
open Planar.QCircuit Planar.Credit
open scoped Classical

variable {V U : Type} {n m r : Nat} {i j x y : V}

theorem count_light (I : Index V n) (P : V → Prop) :
    add I.list (fun x => light (P x)) = I.count P := by
  rw [Index.count,Index.mass,←sum_nat]
  apply sum_ext
  intro i _
  by_cases p : P i <;> simp [light,p]

theorem sum_point (xs : List V) (u : xs.Nodup) {x : V} (mem : x ∈ xs) (p : V → Int) :
    add xs (fun y => if y = x then p y else 0) = p x := by
  rw [add_perm (List.perm_cons_erase mem),cons,ite_eq_left rfl,add_zero,Int.add_zero]
  intro y h
  exact ite_eq_right (u.mem_erase_iff.mp h).1

end Planar.QOrder
