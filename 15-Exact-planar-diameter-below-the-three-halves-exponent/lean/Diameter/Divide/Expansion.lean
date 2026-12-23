module

public import Diameter.Divide.Rank

@[expose] public section

/-!
# Budget for a growing number of subdivision vertices
-/

namespace Diameter.Divide

open Planar.QCircuit Planar.Credit Meter

open Analysis Multiple
variable {V D F : Type} {A : Layout V D} {face : D → F} {m w : D → Nat}
    {n h f W z : Nat} {δ : V → V → Int} {r : Reward V}

def width (W : Nat) := max 1 W
def limit (n _W : Nat) := 12*n
def cuts (w : D → Nat) (W : Nat) (d : D) := w d / width W

theorem width_pos (W : Nat) : 0 < width W := Nat.le_max_left ..

theorem order (I : Index D h) (p : sumOf w I.list ≤ 12*n*W) :
    (enumerate I (cuts w W)).out.n ≤ limit n W := by
  rw [(enumerate_spec ..).1]
  apply Nat.le_of_mul_le_mul_left _ (width_pos W)
  rw [←sumOf_mul]
  have l : W ≤ width W := Nat.le_max_right ..
  have t : 12*n*W ≤ width W * limit n W := by
    rw [limit,Nat.mul_comm (width W)]
    exact Nat.mul_le_mul_left _ l
  exact Nat.le_trans (sumOf_le (fun _ _ => Nat.mul_div_le ..)) (Nat.le_trans p t)

theorem bits (b : enough n) (l : n ≤ h) : n.log2 ≤ h.log2 := by
  have un : 0 < n := Nat.lt_of_lt_of_le (Nat.pow_pos (Nat.lt_of_lt_of_le
    (by decide) (capacious b).two)) (lower b)
  exact (Nat.le_log2 (Nat.ne_of_gt (Nat.lt_of_lt_of_le un l))).mpr
    (Nat.le_trans ((Nat.le_log2 (Nat.ne_of_gt un)).mp (Nat.le_refl _)) l)

theorem more (b : enough n) (l : n ≤ h) : enough h :=
  Nat.le_trans b (Nat.div_le_div_right (bits b l))

theorem width_small (b : enough n) (p : W^wider ≤ n) : width W ^ wider ≤ n := by
  cases W with
  | zero =>
    simp only [width,Nat.max_zero,Nat.one_pow]
    exact Nat.le_trans (Nat.pow_pos (Nat.lt_of_lt_of_le (by decide) (capacious b).two))
      (lower b)
  | succ w => rwa [width,Nat.max_eq_right (Nat.succ_pos _)]

theorem enlarged (b : enough n) (p : W^wider ≤ n) (sparse : h ≤ 6*n) (z : Nat) :
    Original (base (n+z)) (Analysis.width (n+z)) (width W) (n+z) (h+z*2) :=
  allowed (more b (Nat.le_add_right ..))
    (Nat.le_trans (width_small b p) (Nat.le_add_right ..)) (by omega)

abbrev expansionBudget (n W : Nat) := solverBudget+loss (base n) W+200

theorem grow_width (b : enough n) (z : Nat) :
    loss (base (n+z)) (width W) ≤ loss (base n) W := by
  have le : base n ≤ base (n+z) := Nat.pow_le_pow_right (by decide)
    (Nat.div_le_div_right (bits b (Nat.le_add_right ..)))
  have ok (v : Nat) (h : W ≤ base n^v) : width W ≤ base (n+z)^v :=
    Nat.max_le.mpr ⟨Nat.pow_pos (Nat.lt_of_lt_of_le
      (Nat.lt_of_lt_of_le (by decide) (capacious b).two) le),Nat.le_trans h (Nat.pow_le_pow_left le _)⟩
  apply Nat.mul_le_mul_right
  unfold jump
  by_cases h : W ≤ base n^shortPower
  · rw [ite_eq_left h,ite_eq_left (ok _ h)];decide
  rw [ite_eq_right h]
  by_cases p : W ≤ base n^mediumPower
  · rw [ite_eq_left p,ite_eq_left (ok _ p)]
    split <;> decide
  rw [ite_eq_right p]
  split
  · decide
  split <;> decide

theorem transfer (b : enough n)
    (size : z ≤ limit n W) {a : Nat}
    (q : Power (base (n+z)) a (solverBudget+loss (base (n+z)) (width W)+50)) :
    Power (base n) a (expansionBudget n W) := by
  have x : Power (base n) (n+z) (E+20) := by
    apply Power.down _ (Nat.add_le_add_left size n)
    have space := (capacious b).toBase
    power_setup space
    have := upper b
    unfold limit
    closed_cost
  have t : Power (base (n+z)) a (solverBudget+loss (base n) W+50) :=
    q.lift (capacious (more b (Nat.le_add_right ..))).two
      (Nat.add_le_add_right (Nat.add_le_add_left (grow_width b z) _) _)
  have low := lower (more b (Nat.le_add_right n z))
  unfold Power
  apply (Nat.pow_le_pow_iff_left (n:=E) (by decide)).mp
  apply Nat.le_trans (Nat.pow_le_pow_left t.out E)
  rw [←Nat.pow_mul,Nat.mul_comm,Nat.pow_mul]
  apply Nat.le_trans (Nat.pow_le_pow_left (Nat.le_trans low x.out) _)
  rw [←Nat.pow_mul,←Nat.pow_mul]
  apply Nat.pow_le_pow_right (Nat.lt_of_lt_of_le (by decide) (capacious b).two)
  unfold expansionBudget
  scale_cases (base n) W <;> decide

theorem keep_bounds (b : enough n) (size : r.Bounds (base n^(4*E))) (z : Nat) :
    r.Bounds (base (n+z)^(4*E)) := by
  have le : base n ≤ base (n+z) := Nat.pow_le_pow_right (by decide)
    (Nat.div_le_div_right (bits b (Nat.le_add_right ..)))
  have a := Nat.pow_le_pow_left le (4*E)
  exact size.more a

end Diameter.Divide
