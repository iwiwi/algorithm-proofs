module
public import Reach.DoubleMeter

@[expose] public section

/-! Charge the lists before eliminating empty blocks as well
as the final candidates and all dyadic node names. -/
namespace Reach.Code
open Contours Signs Same Gap Prune Publish Brush Assembly
variable {n i j k p x y z a : Nat} {u b : Bool}
  {c : Frame Nat} {T : PredV Nat} {E : Net Nat} {pos : Nat → Nat}
  {l : List Arc} {v w : List Nat} {s t : Sheet Nat} {R : List Record} {L : Pieces}

theorem paid_list (n pos k l v) :
    (annotate n pos k l v []).length ≤ visits (annotate n pos k l v []) := by
  induction k generalizing l v with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [annotate]
    split
    · rw [List.append_nil,leaf_listing,List.length_map,base,List.length_map]
      cases v with
      | nil => simp
      | cons => exact Nat.le_mul_of_pos_right _ (by simp)
    · rename_i h
      let o := prepare l pos n v
      dsimp only
      rw [annotate_append n pos k o.left o.r]
      let L := annotate n pos k o.left o.r []
      let M := annotate n pos k o.right o.s []
      have a : L.length ≤ visits L := ih _ _
      have b : M.length ≤ visits M := ih _ _
      change (_::_::_).length ≤ v.length + (v.length + visits (L++M))
      rw [visits_join,List.length_cons,List.length_cons,List.length_append]
      change L.length+M.length+1+1 ≤ _
      omega

theorem paid_side (c l u) : (side c l u).length ≤ tries (side c l u) := by
  unfold side
  dsimp only
  rw [catalog_sum,List.length_map]
  exact paid_list _ _ _ _ _

theorem pre_cost (g : Drawn c T E) (h : Cert E (graph l) T) :
    tries (raw c l) ≤ visitsAt (total c) ∧ (raw c l).length ≤ tries (raw c l)+2 := by
  have part (u) : tries (side c l u) ≤ heightRate c*(3*c.len u) :=
    Nat.le_trans (side_cost g h u).2
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right
        (Nat.mul_le_mul_left _ (lg_mono (each_part c u))) _))
  have z := Nat.add_le_add (part false) (part true)
  rw [← Nat.mul_add,← Nat.mul_add] at z
  have t : tries [over c l false,over c l true] = total c := by
    simp [tries,request,over,total,Nat.add_comm]
  unfold raw
  rw [sum_tries,sum_tries,t,List.length_append,List.length_append]
  have := paid_side c l false
  have := paid_side c l true
  exact ⟨Nat.add_le_add_right z _,by simp only [List.length_cons,List.length_nil]; omega⟩

theorem available (g : Drawn c T E) (h : Cert E (graph l) T) :
    (inventory (dataList (instructions c l))).length ≤ 12*total c := by
  have t := filter_plan (plan g h)
  rw [inventory_eq,show dataList (instructions c l) = slices c l from copies _ _,slices]
  exact Nat.le_trans (stock_size (nonempty_cells _)) (by have := t.targets; omega)

end Reach.Code
