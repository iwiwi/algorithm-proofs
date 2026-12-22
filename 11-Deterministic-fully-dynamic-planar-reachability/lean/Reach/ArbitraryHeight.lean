module
public import Reach.Pools

@[expose] public section

/-! Explicit factors for an arbitrary logarithmic height constant.
This lets a dynamic topology tree replace the static median hierarchy. -/
namespace Reach.Thirds
open Flux Tape Archive Cost Contours Model
variable {n w h m a c i : Nat}

theorem unit_bound {x : Nat} (le : x ≤ c*units n i) : bound n 1 2 (2*c) i x := by
  have z := Nat.pow_le_pow_left le 2
  rw [units,scale,← Nat.mul_assoc,Nat.mul_pow] at z
  unfold bound
  rw [Nat.pow_one,Nat.mul_assoc 2 c,Nat.mul_pow 2]
  refine Nat.le_trans z (Nat.le_trans (Nat.mul_le_mul_left _ (square n).2) ?_)
  rw [Nat.mul_comm (2^2),Nat.mul_assoc ((c*_)^2)]
  exact Nat.le_refl _

theorem service_product (h w : Nat) :
    serviceMax h w ≤ 20 * (visitsMax h * sizeMax h w) := by
  have size := maximum h w
  have lower : 2*w+6 ≤ perNode w := by unfold perNode; omega
  have grow : sizeMax h w ≤ visitsMax h * sizeMax h w :=
    Nat.le_mul_of_pos_left _ (by unfold visitsMax; omega)
  have cap : workMax h w ≤ 15 * sizeMax h w := by unfold workMax; omega
  have step := Nat.mul_le_mul_left (visitsMax h) cap
  rw [Nat.mul_left_comm (visitsMax h) 15] at step
  unfold serviceMax; omega

def speed (a : Nat) := 20 * (4*a*(4*a*800000))
def factorBytes (a : Nat) := a*60025*12

theorem generic_root (height : h+1 ≤ a*scale n 1) (thin : w ≤ 13*radius n) :
    bound n 1 2 (2*speed a) 4 (serviceMax h w) := by
  have len : visitsMax h ≤ (4*a)*scale n 1 := by
    rw [Nat.mul_assoc]; unfold visitsMax; omega
  have one := units_mul len (table_scale thin)
  have both := units_mul len one
  apply unit_bound
  refine Nat.le_trans (service_product h w) ?_
  unfold speed
  rw [Nat.mul_assoc 20]
  exact Nat.mul_le_mul_left 20 both

theorem generic_linear (height : h+1 ≤ a*scale n 1) (thin : w ≤ 13*radius n)
    (edges : m ≤ 2*n) : bound n 1 1 (factorBytes a) 3 (storageMax h w m) := by
  have z := scale_mul height (rate_scale thin)
  rw [storageMax,← Nat.mul_assoc]
  have k : 6*m ≤ 12*(n+2) := by omega
  have tot := Nat.mul_le_mul z k
  unfold bound
  unfold scale at tot
  rw [Nat.pow_one,Nat.pow_one,Nat.pow_one]
  refine Nat.le_trans tot ?_
  rw [← Nat.mul_assoc,Nat.mul_right_comm (a*60025)]
  exact Nat.le_refl _

end Reach.Thirds
