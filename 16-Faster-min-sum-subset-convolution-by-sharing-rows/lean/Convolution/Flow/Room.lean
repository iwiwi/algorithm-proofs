module

public import Convolution.Flow.Gather
public import Convolution.Equality.Data

@[expose] public section
set_option autoImplicit false

/-! Separate prices for peak storage and work on a split. -/

namespace MSSC
namespace SplitPlan
variable (t : SplitPlan)

/-- Store all tested addresses during leader selection, only useful
right offers during the join, and the requested cells during recovery. -/
def filtered := min t.rowCount (binom t.m t.p * binom t.p t.A)
def stock := max (t.rowCount * 2^t.k)
  (max (t.rowCount * binom t.d t.y) (t.filtered * binom t.d t.k))

theorem stock_le : t.stock ≤ t.rowCount*2^t.d := by
  refine Nat.max_le.mpr ⟨Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) t.k_d),?_⟩
  exact Nat.max_le.mpr ⟨Nat.mul_le_mul_left _ (binom_le ..),
    Nat.mul_le_mul (Nat.min_le_left ..) (binom_le ..)⟩

def room := 3^t.m + 2^t.m*2^t.d*2^t.k + t.stock + 3^t.d +
  (t.budget / (t.boost+1) + 1)
def midRoom := factor t.capacity*t.room
def endRoom := factor t.capacity*t.midRoom

theorem provision : t.budget ≤ (t.boost+1)*t.room := by
  apply Nat.le_trans (Nat.le_of_lt (cover_lower _ (Nat.succ_pos t.boost)))
  exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
theorem prefixRoom : 3^t.m ≤ t.room := by
  unfold room
  apply Nat.le_trans _ (Nat.le_add_right _ _)
  exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (Nat.le_add_right _ _)
theorem bitsRoom : 2^t.m*2^t.d*2^t.k ≤ t.room := by
  unfold room
  apply Nat.le_trans _ (Nat.le_add_right _ _)
  exact Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)) (Nat.le_add_right _ _)
theorem stockRoom : t.stock ≤ t.room := by
  unfold room
  apply Nat.le_trans _ (Nat.le_add_right _ _)
  exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
theorem leadRoom : t.rowCount*2^t.k ≤ t.room :=
  Nat.le_trans (Nat.le_max_left ..) t.stockRoom
theorem offerRoom : t.rowCount*binom t.d t.y ≤ t.room :=
  Nat.le_trans (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)) t.stockRoom
theorem cellRoom : t.filtered*binom t.d t.k ≤ t.room :=
  Nat.le_trans (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)) t.stockRoom
theorem partsRoom : 3^t.d ≤ t.room := by
  unfold room
  apply Nat.le_trans _ (Nat.le_add_right _ _)
  exact Nat.le_add_left _ _
theorem cubeRoom : 2^t.n ≤ t.room := by
  rw [← t.dim,Nat.pow_add]
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))) t.bitsRoom
theorem suffixRoom : 2^t.d*2^t.k ≤ t.room := by
  exact Nat.le_trans (Nat.le_mul_of_pos_left _ (show 0 < 2^t.m from Nat.pow_pos (by decide)))
    (by rw [← Nat.mul_assoc]; exact t.bitsRoom)
theorem roomPos : 0 < t.room := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) t.cubeRoom
theorem firstRoom : t.room ≤ t.midRoom := Nat.le_mul_of_pos_left _ (factor_pos _)
theorem secondRoom : t.midRoom ≤ t.endRoom := Nat.le_mul_of_pos_left _ (factor_pos _)
theorem finalRoom : t.room ≤ t.endRoom := Nat.le_trans t.firstRoom t.secondRoom

end SplitPlan

namespace Configured
variable {I A : Type} [Model A] {n : I → Nat} {x : I → A} {t : I → SplitPlan}

theorem roomSize (h : Configured n x t) : Small n (fun i => (t i).room) := by
  have u := (h.m.binom h.right).small.mul (h.m.sub h.right).pow2.small
  have v := h.m.pow2.small.mul h.d.pow2.small
  exact ((((((h.m.power 3).small).add (v.mul h.k.pow2.small)).add
    ((u.mul h.d.pow2.small).le (fun _ => SplitPlan.stock_le _))).add (h.d.power 3).small).add
      ((h.baseSize.le (fun _ => Nat.div_le_self _ _)).add (.const 1)))

theorem midRoomSize (h : Configured n x t) : Small n (fun i => (t i).midRoom) :=
  h.capacity.span.pow2.small.mul h.roomSize
theorem endRoomSize (h : Configured n x t) : Small n (fun i => (t i).endRoom) :=
  h.capacity.span.pow2.small.mul h.midRoomSize

def roomCube (h : Configured n x t) : Batch n x (fun i => cube (t i).n) (fun i => (t i).room) :=
  (h.N.fast.cube h.N.poly).grow (.by_le fun _ => SplitPlan.cubeRoom _)
def endCube (h : Configured n x t) :
    Batch n x (fun i => cube (t i).n) (fun i => (t i).endRoom) :=
  h.roomCube.grow (.by_le fun _ => SplitPlan.finalRoom _)

end Configured
end MSSC
