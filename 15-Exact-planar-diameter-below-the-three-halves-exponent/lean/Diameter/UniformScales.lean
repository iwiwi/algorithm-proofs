module

public import Diameter.SimpleInput
public import Diameter.Problem

@[expose] public section

/-!
# Uniform parameters and elimination of the rounded base

The computation tests the quotient of a bit length, so that even
the small-input branch never constructs the asymptotic cutoff.
-/

namespace Diameter.Analysis

def level (n : Nat) := n.log2 / E
def base (n : Nat) := 2 ^ level n
def width (n : Nat) := 1024*(n.log2+2)
def enough (n : Nat) := 4096*E ≤ level n
instance (n : Nat) : Decidable (enough n) := inferInstanceAs (Decidable (4096*E ≤ level n))

theorem squares {u : Nat} (h : 4 ≤ u) : u*u ≤ 2^u := by
  induction u with
  | zero => omega
  | succ i ih =>
    by_cases s : 4 ≤ i
    · have a := ih s
      have p := Nat.mul_le_mul_left i s
      rw [Nat.succ_mul,Nat.mul_succ,Nat.pow_succ]
      omega
    have e : i = 3 := by omega
    subst i
    decide

variable {n W : Nat}

theorem length_le (n : Nat) : level n * E ≤ n.log2 :=
  Nat.div_mul_le_self _ _

theorem length_gt (n : Nat) : n.log2 < E * (level n + 1) :=
  Nat.lt_mul_div_succ n.log2 (by decide)

theorem capacious (t : enough n) : Space (base n) (width n) := by
  have e : 4096*26843545600 ≤ level n := t
  have l : level n * 26843545600 ≤ n.log2 := length_le n
  have g : n.log2 < 26843545600 * (level n + 1) := length_gt n
  refine ⟨⟨?_,?_⟩,?_⟩
  · exact Nat.pow_le_pow_right (n:=2) (i:=60) (by decide) (by omega)
  · apply Nat.le_trans _ (squares (u:=level n) (by omega))
    apply Nat.le_trans _ (Nat.mul_le_mul_right (level n) e)
    unfold width
    omega
  unfold base
  rw [← Nat.pow_mul]
  apply Nat.pow_lt_pow_right (by decide)
  change level n * 1717986918400 < 1024*(n.log2+2)
  omega

theorem lower (t : enough n) : base n ^ E ≤ n := by
  have ne : n ≠ 0 := by
    intro e
    subst n
    exact (by decide : ¬enough 0) t
  rw [base,← Nat.pow_mul]
  exact (Nat.le_log2 ne).mp (length_le n)

theorem upper (t : enough n) : Power (base n) n (E+1) := by
  have e : 4096*26843545600 ≤ level n := t
  have g : n.log2 < 26843545600 * (level n + 1) := length_gt n
  apply Power.down _ (Nat.le_of_lt Nat.lt_log2_self)
  unfold Power base
  rw [← Nat.pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  change n.log2+1 ≤ level n * 26843545601
  omega

abbrev timeBudget (n W : Nat) := solverBudget+loss (base n) W+26800

theorem prices (t : enough n) (p : W^exponent ≤ n) : Power (base n) W shortPower := by
  apply (Nat.pow_le_pow_iff_left (n:=exponent) (by decide)).mp
  rw [← Nat.pow_mul]
  exact Nat.le_trans p ((upper t).lift (capacious t).two (by decide))

theorem loss_zero (t : enough n) (p : W^exponent ≤ n) : loss (base n) W = 0 := by
  rw [loss,jump,ite_eq_left (prices t p).out,Nat.zero_mul]

theorem loss_middle (t : enough n) (p : W^medium ≤ n) : loss (base n) W ≤ Q := by
  have h : W ≤ base n^mediumPower := by
    apply (Nat.pow_le_pow_iff_left (n:=medium) (by decide)).mp
    rw [← Nat.pow_mul]
    exact Nat.le_trans p ((upper t).lift (capacious t).two (by decide))
  rw [loss,jump,ite_eq_left h]
  split <;> decide

theorem rounded {h : Nat} (t : enough n) (p : W^exponent ≤ n) (r : h ≤ 6*n) :
    Original (base n) (width n) W n h := ⟨capacious t,(prices t p).lift (capacious t).two (by decide),lower t,upper t,r⟩

theorem allowed {h : Nat} (t : enough n) (p : W^wider ≤ n) (r : h ≤ 6*n) :
    Original (base n) (width n) W n h := by
  refine ⟨capacious t,?_,lower t,upper t,r⟩
  apply (Nat.pow_le_pow_iff_left (n:=wider) (by decide)).mp
  rw [← Nat.pow_mul]
  exact Nat.le_trans p ((upper t).lift (capacious t).two (by decide))

theorem eventually {n : Nat} (p : 2^((4096*E)*E) ≤ n) : enough n := by
  have ne : n ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) p)
  exact (Nat.le_div_iff_mul_le (by decide : 0 < E)).mpr ((Nat.le_log2 ne).mpr p)

end Diameter.Analysis
