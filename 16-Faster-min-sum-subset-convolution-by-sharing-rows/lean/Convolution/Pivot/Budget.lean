module

public import Convolution.Pivot.Program

@[expose] public section
set_option autoImplicit false

/-! The polynomial selection work and all of its short records
fit in one digit-width allowance for sufficiently long inputs. -/

namespace MSSC.Pivot

def amount (n : Nat) := 4^n

theorem inflate (n e : Nat) :
    (amount n + 2)^e * (1+1) ≤ 2^(4*e*e + 2*e + 1) * 2^(n*n) := by
  have h : amount n + 2 ≤ 2^(2*n+2) := by
    rw [Nat.pow_add,Nat.pow_mul,show 2^2 = 4 from rfl,amount]
    have : 0 < 4^n := Nat.pow_pos (by decide)
    omega
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h e))
  rw [← Nat.pow_mul,← Nat.pow_succ,← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.add_mul,Nat.mul_right_comm]
  by_cases j : 2*e ≤ n
  · have := Nat.mul_le_mul_right n j; omega
  · have h := Nat.mul_le_mul_left (2*e) (Nat.le_of_not_ge j)
    rw [show 2*e*(2*e) = 4*e*e by rw [Nat.mul_mul_mul_comm,← Nat.mul_assoc (2*2) e e]] at h
    omega

variable {I A B : Type} [Model A] [Model B] {x : I → A} {y : I → B}
    {n d w : I → Nat}

/-- The actual exponent in the short computation is exposed here.
A larger exponent works for the same program. -/
def Degree (h : Fast d x y) (e : Nat) : Prop :=
  ∀ i, Performs h.program (x i) (y i) ((d i + 2)^e * (1+1))

theorem Degree.up {g : Fast d x y} {e k : Nat} (h : Degree g e) (le : e ≤ k) :
    Degree g k :=
  fun _ => (h _).weaken (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) le))

/-- Invoke the fixed program on a subfamily. The power is a
certificate of its charge and never becomes program data. -/
def pay {J : Type} {c u : J → Nat} (h : Fast d x y) (f : J → I)
    (cost : ∀ j, ∃ e : Nat, Degree h e ∧
      (d (f j)+2)^e*(1+1) ≤ (c j+2)*(u j+1)) :
    Work c (fun j => x (f j)) (fun j => y (f j)) u := by
  refine ⟨h.program,1,?_⟩
  intro j
  obtain ⟨k,hk,he⟩ := cost j
  rw [Nat.pow_one]
  exact (hk _).weaken he

theorem poly_d (d : I → Nat) : Poly (fun i => amount (d i)) d := by
  apply (Poly.base _).mono
  intro i
  exact Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
    (Nat.pow_le_pow_left (by decide : 2 ≤ 4) _)

theorem poly_cube (d : I → Nat) : Poly (fun i => amount (d i)) (fun i => 2^d i) :=
  (Poly.base _).mono fun _ => Nat.pow_le_pow_left (by decide) _

theorem poly_all (d : I → Nat) : Poly (fun i => amount (d i)) (fun i => 3^d i) :=
  (Poly.base _).mono fun _ => Nat.pow_le_pow_left (by decide) _

end MSSC.Pivot
