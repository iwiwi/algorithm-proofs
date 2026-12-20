module

public import DynamicLIS.RamTrail

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace DynamicLIS.Square.RAM
open Machine Dual

variable {K : Type} {x y z : Value K} {a c : Code}
  {i j k m n W t u b lo hi : Nat} {ed : Edit K} {ws xs ys : List K} {A : K}
  {f d r w : Ref K} {last : Bool}

variable {B B' : Buffer K}

variable {R S T : Bank K} {D E : Storage K}

variable [LT K] [DecidableLT K] {cpu : CPU K}

variable {s s' : Stage K} {mode : Frame K}

variable {v v' v'' : Device K}

def nearLinear (C n : Nat) := C*(logFactor n)^2*(n+1)
def squareRoot (C n b : Nat) := C*(logFactor n)^2*b

theorem log_upper (n : Nat) : logFactor n≤n+1 := by
  have : (n+1).log2<n+1 := (Nat.log2_lt (by omega)).mpr Nat.lt_two_pow_self
  unfold logFactor;omega

theorem pre_ticks_aux (R n : Nat) :
    startup n+initialTicks n ≤ nearLinear (500000000000+R) n := by
  have hl := log_upper n
  have hn := scale_min n
  have hc : 500000000000≤500000000000+R := Nat.le_add_right _ _
  calc
    _ ≤ 500000000000*scaleWords n := by unfold startup initialTicks arena;omega
    _ ≤ (500000000000+R)*scaleWords n := Nat.mul_le_mul_right _ hc
    _ = _ := by rw [nearLinear,Nat.mul_assoc];rfl

theorem edit_ticks_aux (R n b : Nat) : editTicks n b ≤ squareRoot (500000000000+R) n b := by
  have hc : 500000000000≤500000000000+R := Nat.le_add_right _ _
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

theorem peak_aux (R n : Nat) : 5*arena n+R≤nearLinear (500000000000+R) n := by
  have h : 1≤scaleWords n := Nat.le_trans (Nat.succ_pos n) (scale_min n)
  have hr := Nat.mul_le_mul_left R h
  rw [Nat.mul_one] at hr
  rw [nearLinear,Nat.mul_assoc]
  change 5*arena n+R≤(500000000000+R)*scaleWords n
  rw [Nat.add_mul,arena]
  omega

theorem pre_ticks (n : Nat) :
    startup n+initialTicks n ≤ nearLinear (500000000000+(romCost program)) n := pre_ticks_aux (romCost program) n

theorem edit_ticks (n b : Nat) : editTicks n b ≤ squareRoot (500000000000+(romCost program)) n b :=
  edit_ticks_aux (romCost program) n b

theorem peak_le (n : Nat) : peakWords n≤nearLinear (500000000000+(romCost program)) n :=
  peak_aux (romCost program) n

theorem near_polynomial (C n : Nat) : nearLinear C n≤C*(n+1)^3 := by
  have hl := log_upper n
  rw [nearLinear,Nat.pow_succ (n+1) 2,←Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _))

theorem width (C n : Nat) : nearLinear C n<2^(logFactor C+3*logFactor n) := by
  have hc : C+1<2^logFactor C := Nat.lt_log2_self
  have hn : n+1<2^logFactor n := Nat.lt_log2_self
  rw [Nat.pow_add,Nat.mul_comm 3, Nat.pow_mul]
  apply Nat.lt_of_le_of_lt (near_polynomial C n)
  have hp : 0<(n+1)^3 := Nat.pow_pos (Nat.succ_pos _)
  have hi : C<2^logFactor C := by omega
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hi hp)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_lt hn) 3))

theorem extent (n : Nat) :
    48 + 2*(n+1) ≤ arena n ∧ arena n ≤ peakWords n ∧ program.length ≤ peakWords n := by
  have h : ∀ (P : List Code) (a : Nat),a≤5*a+romCost P ∧ P.length≤5*a+romCost P := by
    intro P a
    unfold romCost
    omega
  exact ⟨room_min n,h program (arena n)⟩

end DynamicLIS.Square.RAM
