module

public import Diameter.Many.Readout
public import Diameter.Phase.Optimize

@[expose] public section

/-!
# Charging a number of nested searches that can grow with the input

One vertex is always permitted. An additional vertex multiplies
the work bound by a bit length plus two.
-/

namespace Diameter.Many

open Analysis Multiple

def smallSet (n r : Nat) :=
  ((height (Phase.size n)+2)^(r-1))^1048576 ≤ n

variable {n r : Nat} (z : enough n) (s : smallSet n r)
include z

theorem height_cost : Power (base n) (height (Phase.size n)) 3 := by
  have g := (capacious z).toBase
  exact (Average.cap z).steps (Nat.le_trans (by decide) g.big) g.two

theorem bits_cost : Power (base n) (bits n (Phase.size n)) 3 := by
  have := upper z
  have g := (capacious z).toBase
  apply Power.steps (a:=6*E) _ (Nat.le_trans (by decide) g.big) g.two
  power_setup g
  unfold Phase.size
  closed_cost

include s

theorem factor : Power (base n) ((height (Phase.size n)+2)^r) 25710 := by
  have a : Power (base n) ((height (Phase.size n)+2)^(r-1)) 25700 := by
    apply (Nat.pow_le_pow_iff_left (n:=1048576) (by decide)).mp
    rw [←Nat.pow_mul (base n) 25700 1048576]
    have v : Power (base n) n (25700*1048576) := (upper z).lift (capacious z).two (by decide)
    unfold smallSet at s
    exact Nat.le_trans s v.out
  have := height_cost z
  have g := (capacious z).toBase
  power_setup g
  apply Power.down _ (Nat.pow_le_pow_right (by omega) (by omega : r ≤ r-1+1))
  rw [Nat.pow_succ]
  closed_cost

theorem layers : Power (base n) r 25710 :=
  (factor z s).down (Nat.le_trans (Nat.le_of_lt (Nat.lt_two_pow_self))
    (Nat.pow_le_pow_left (Nat.le_add_left ..) r))

theorem cost {W : Nat} :
    Power (base n)
      (2+5*n+span n (Phase.size n) (base n^(Divide.expansionBudget n W+80)) r+6)
      (Divide.expansionBudget n W+25850) := by
  have g := (capacious z).toBase
  have := upper z
  have := bits_cost z
  have := factor z s
  have c : Power (base n) (base n^(Divide.expansionBudget n W+80)) (Divide.expansionBudget n W+80) :=
    Nat.le_refl _
  power_setup g
  unfold span shift fee
  unfold Divide.expansionBudget at *
  scale_cases (base n) W <;> closed_cost

end Diameter.Many
