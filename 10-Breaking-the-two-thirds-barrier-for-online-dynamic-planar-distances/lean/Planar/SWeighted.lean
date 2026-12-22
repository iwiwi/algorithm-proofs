module
public import Planar.SDetour

@[expose] public section

noncomputable section
namespace Planar.SCPU
open QCircuit Credit QBox QOrder
open scoped Classical
variable {A B : Type}

theorem total_cut (L : List A) (q : A → Bool) (w : A → Nat) :
    total w (L.filter q) ≤ total w L := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons x L ih =>
    rw [List.filter_cons,total]
    split
    · exact Nat.add_le_add_left ih _
    · exact Nat.le_trans ih (Nat.le_add_left ..)

theorem total_flat (L : List A) (h : A → List B) (w : B → Nat) :
    total w (L.flatMap h) = total (fun i => total w (h i)) L := by
  induction L <;> simp_all [total,QPiece.total_append]

namespace Weigh
variable {p : Plane} {b : Bands p} {X Y : List Nat} {r : Nat}
  (u v : Nat → Nat)
def measure (z : Box) := total u z.rows + total v z.cols

theorem sum (X : List Nat) (r : Nat) :
    total u (left X r) + total u (right X r) = total u X := by
  unfold left right part
  rw [total_filter,total_filter,←total_add]
  apply total_congr
  intro i _;unfold opp;split <;> simp_all

theorem halves_cost (r : Nat) (X : List Nat) :
    total (measure u u) (halves r X) ≤ (r+1)*(2*total u X) := by
  induction r generalizing X with
  | zero => simp [halves,total,measure];omega
  | succ r ih =>
    rw [halves];split
    · exact Nat.zero_le _
    have m := Nat.add_le_add (ih (left X r)) (ih (right X r))
    rw [←Nat.mul_add,←Nat.mul_add,sum] at m
    rw [total,total,QPiece.total_append,Nat.succ_mul (r+1)]
    dsimp only [measure]
    have := sum u X r
    omega

theorem levels_cost (b : Bands p) (X Y : List Nat) :
    total (measure u v) (levels b X Y) ≤ 3*(total u X+total v Y) := by
  have h (c : Int) : measure u v (colored b X Y c) ≤ total u X + total v Y :=
    Nat.add_le_add_right (total_cut ..) _
  have := h b.top
  have := h (b.top-2)
  have := h (b.top-4)
  simp only [levels,total]
  omega

theorem disjoint (a : Data b X Y) (q : Block Y id (r+1)) :
    total u (pass b (pass b X Y) (left Y r)) + total u (pass b (pass b X Y) (right Y r)) ≤
      total u (pass b X Y) := by
  unfold pass part
  rw [total_filter,total_filter _ u (mixed b (right Y r)),←total_add]
  apply total_le
  intro i h
  split <;> split <;> first | omega | exact (a.disjoint q (pass_sub b h) (by assumption) (by assumption)).elim

theorem band_cost (a : Data b X Y) (q : Block Y id r) :
    total (measure u v) (rectangles b r X Y) ≤
    3*(total u X+total v Y)+3*r*(2*total u (pass b X Y)+total v Y) := by
  induction r generalizing X Y with
  | zero =>
    rw [rectangles,Nat.mul_zero,Nat.zero_mul,Nat.add_zero]
    exact levels_cost ..
  | succ r ih =>
    rw [rectangles];dsimp only;split
    · exact Nat.le_trans (levels_cost ..) (Nat.le_add_right ..)
    have l := ih (a.sub (pass_sub b (Y:=Y)) inside_left) (left_block q)
    have t := ih (a.sub (pass_sub b (Y:=Y)) inside_right) (right_block q)
    have z := Nat.mul_le_mul_left (3*r) (Nat.add_le_add_right
      (Nat.mul_le_mul_left 2 (disjoint u a q)) (total v Y))
    rw [←sum v Y r,Nat.mul_add 2,show ∀ a b c d : Nat, a+b+(c+d) = a+c+(b+d) from
      fun _ _ _ _ => by omega,Nat.mul_add (3*r),sum] at z
    rw [QPiece.total_append,QPiece.total_append,Nat.mul_succ 3,Nat.add_mul (3*r)]
    apply Nat.add_le_add (levels_cost u v b X Y)
    have := sum v Y r
    omega

theorem band (a : Data b X Y) (q : Block Y id r) :
    total (measure u v) (rectangles b r X Y) ≤ 6*(r+1)*(total u X+total v Y) := by
  have s : total u (pass b X Y) ≤ total u X := total_cut ..
  have t := band_cost u v a q
  have y := Nat.mul_le_mul_left (3*r)
    (show 2*total u (pass b X Y)+total v Y ≤ 2*(total u X+total v Y) by omega)
  rw [←Nat.mul_assoc,Nat.mul_right_comm 3 r 2,show 3*2=6 by decide] at y
  rw [Nat.mul_succ,Nat.add_mul]
  omega

end Weigh
end Planar.SCPU
