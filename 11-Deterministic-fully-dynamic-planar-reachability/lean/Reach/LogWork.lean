module
public import Reach.Dimensions

@[expose] public section

/-! Explicit polylogarithmic factors in the combinatorial work model. -/
namespace Reach.Thirds
open Flux Tape Contours Cost Model Tape.Archive
variable {n m h w a b i j c d : Nat}

def scale (n d : Nat) := (logScale n)^d
def units (n d : Nat) := scale n d * radius n

theorem scale_mul (x : a ≤ c*scale n i) (y : b ≤ d*scale n j) :
    a*b ≤ (c*d)*scale n (i+j) := by
  refine Nat.le_trans (Nat.mul_le_mul x y) ?_
  unfold scale
  rw [Nat.pow_add]
  exact Nat.le_of_eq (by ac_rfl)

theorem units_mul (x : a ≤ c*scale n i) (y : b ≤ d*units n j) :
    a*b ≤ (c*d)*units n (i+j) := by
  refine Nat.le_trans (Nat.mul_le_mul x y) ?_
  unfold units scale
  rw [Nat.pow_add]
  exact Nat.le_of_eq (by ac_rfl)

theorem scale_up (n i : Nat) : scale n i ≤ scale n (i+1) := by
  unfold scale
  rw [Nat.pow_succ]
  exact Nat.le_mul_of_pos_right _ (by unfold logScale; omega)

theorem units_up (n i : Nat) : units n i ≤ units n (i+1) :=
  Nat.mul_le_mul_right _ (scale_up _ _)

theorem roots (n : Nat) : units n 0 = radius n := by simp [units,scale]
theorem first_scale (n : Nat) : scale n 1 = logScale n := by simp [scale]

theorem rate_scale (thin : w ≤ 13*radius n) : rate w + 1 ≤ 60025*scale n 2 := by
  have t := thin_log thin
  have a : 1 ≤ logScale n := Nat.le_add_left _ _
  have l : work w ≤ 100*scale n 1 := by rw [first_scale]; unfold work; omega
  have r : 64*w.log2+136 ≤ 600*scale n 1 := by rw [first_scale]; omega
  have z := scale_mul l r
  have b := scale_up n 1
  rw [first_scale] at b
  simp only [Nat.reduceAdd] at z b
  unfold rate
  omega

theorem short_levels (height : h ≤ 6*n.log2) :
    h + 1 ≤ 7*scale n 1 ∧ visitsMax h ≤ 25*scale n 1 := by
  have t := lg_mono (Nat.le_add_right n 2)
  unfold visitsMax
  rw [first_scale]
  unfold logScale
  omega

theorem table_scale (thin : w ≤ 13*radius n) : perNode w ≤ 800000*units n 2 := by
  have t := rate_scale thin
  have b : w ≤ 13*units n 0 := by rw [roots]; exact thin
  have k := units_mul (Nat.le_trans (Nat.le_add_right (rate w) 1) t) b
  have l := units_up n 0
  have r := units_up n 1
  have a := radius_pos n
  rw [← roots] at a
  simp only [Nat.reduceAdd] at l r k
  rw [perNode,arc_rate]
  omega

theorem service_scale (height : h ≤ 6*n.log2) (thin : w ≤ 13*radius n) :
    serviceMax h w ≤ 1200000000*units n 4 := by
  have v := (short_levels height).2
  have k : sizeMax h w ≤ 20000000*units n 3 := units_mul v (table_scale thin)
  have a := radius_pos n
  rw [← roots] at a thin
  have r := units_up n 0
  have s := units_up n 1
  have t := units_up n 2
  have u := units_up n 3
  simp only [Nat.reduceAdd] at r s t u
  have w' : workMax h w ≤ 41000000*units n 3 := by unfold workMax; omega
  have bound := units_mul v w'
  simp only [Nat.reduceAdd] at bound
  unfold serviceMax
  omega

theorem service_root (height : h ≤ 6*n.log2) (thin : w ≤ 13*radius n) :
    bound n 1 2 2400000000 4 (serviceMax h w) := by
  have z := Nat.pow_le_pow_left (service_scale height thin) 2
  rw [units,scale,← Nat.mul_assoc,Nat.mul_pow] at z
  unfold bound
  rw [Nat.pow_one,show 2400000000 = 1200000000*2 by decide]
  refine Nat.le_trans z (Nat.le_trans (Nat.mul_le_mul_left _ (square n).2) ?_)
  rw [Nat.mul_right_comm 1200000000 2,Nat.mul_pow _ 2 2]
  rw [Nat.mul_assoc ((1200000000*_)^2)]
  exact Nat.le_refl _

theorem space_linear (height : h ≤ 6*n.log2) (thin : w ≤ 13*radius n)
    (edges : m ≤ 2*n) : bound n 1 1 5042100 3 (storageMax h w m) := by
  have z := scale_mul (short_levels height).1 (rate_scale thin)
  rw [storageMax,← Nat.mul_assoc]
  have k : 6*m ≤ 12*(n+2) := by omega
  have tot := Nat.mul_le_mul z k
  unfold bound
  unfold scale at tot
  rw [Nat.pow_one,Nat.pow_one,Nat.pow_one]
  refine Nat.le_trans tot ?_
  rw [← Nat.mul_assoc,Nat.mul_right_comm (7*60025)]
  exact Nat.le_refl _

end Reach.Thirds
