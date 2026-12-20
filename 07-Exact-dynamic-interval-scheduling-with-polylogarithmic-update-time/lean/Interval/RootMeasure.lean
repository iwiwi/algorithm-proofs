module

public import Std

@[expose] public section

/-!
A discrete square-root measure for the packing argument. All numbers
are ordinary naturals. The scale leaves explicit slack for rounding.
None of these functions are run by a scheduler.
-/
namespace Interval.Retention

def floorRoot : Nat → Nat
  | 0 => 0
  | n+1 =>
    let r := floorRoot n
    if (r+1)*(r+1) ≤ n+1 then r+1 else r

theorem square_mono {a b : Nat} (h : a*a ≤ b*b) : a ≤ b := by
  by_cases le : b < a
  · have hh := Nat.pow_lt_pow_left le (show 2 ≠ 0 by decide)
    rw [Nat.pow_two, Nat.pow_two] at hh
    omega
  omega

theorem floorRoot_bounds (n : Nat) :
    floorRoot n * floorRoot n ≤ n ∧ n < (floorRoot n+1)*(floorRoot n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [floorRoot]
    split
    next h =>
      have more (u : Nat) : u*u < (u+1)*(u+1) := by
        rw [Nat.succ_mul, Nat.mul_succ]
        omega
      exact ⟨h, Nat.lt_of_le_of_lt (by omega) (more (floorRoot n+1))⟩
    next h => exact ⟨Nat.le.step ih.1, Nat.lt_of_not_ge h⟩

def mass (n : Nat) := floorRoot (65536*n)

theorem sq_le (x : Nat) : mass x * mass x ≤ 65536*x := (floorRoot_bounds _).1

theorem lt_sq (x : Nat) : 65536*x < (mass x+1)*(mass x+1) := (floorRoot_bounds _).2

theorem below {t x : Nat} (h : t*t ≤ 65536*x) : t ≤ mass x := by
  by_cases le : t ≤ mass x
  · exact le
  have u := Nat.mul_self_le_mul_self (show mass x+1 ≤ t by omega)
  have b := lt_sq x
  omega

theorem mass_le {x t : Nat} (h : 65536*x ≤ t*t) : mass x ≤ t :=
  square_mono (Nat.le_trans (sq_le x) h)

theorem mono {a b : Nat} (h : a ≤ b) : mass a ≤ mass b :=
  below (Nat.le_trans (sq_le a) (Nat.mul_le_mul_left _ h))

theorem scale_min (a b : Nat) : 256*min a b ≤ mass (a*b) := by
  apply below
  rw [Nat.mul_mul_mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.min_le_left _ _) (Nat.min_le_right _ _))

theorem scale_ratio {a b p q : Nat} (h : p*p*a ≤ q*q*b) :
    p*mass a ≤ q*(mass b+1) := by
  apply square_mono
  rw [Nat.mul_mul_mul_comm p, Nat.mul_mul_mul_comm q]
  calc
    _ ≤ p*p*(65536*a) := Nat.mul_le_mul_left _ (sq_le a)
    _ = 65536*(p*p*a) := by grind
    _ ≤ 65536*(q*q*b) := Nat.mul_le_mul_left _ h
    _ = q*q*(65536*b) := by grind
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_of_lt (lt_sq b))

theorem twice {a b : Nat} (h : 4*a ≤ b) : 2*mass a ≤ mass b := by
  apply below
  rw [Nat.mul_mul_mul_comm]
  calc
    _ ≤ 4*(65536*a) := Nat.mul_le_mul_left _ (sq_le a)
    _ = 65536*(4*a) := by grind
    _ ≤ _ := Nat.mul_le_mul_left _ h

theorem two_prod (x y : Nat) : 2*x*y ≤ x*x+y*y := by
  rcases Nat.le_total x y with h|h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have : 2*x*(x+k)+k*k = x*x+(x+k)*(x+k) := by grind
    omega
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have : 2*(y+k)*y+k*k = (y+k)*(y+k)+y*y := by grind
    omega

theorem cross (a b m n : Nat) :
    2*mass (a*m)*mass (b*n) ≤ 65536*(a*n + b*m) := by
  apply square_mono
  calc
    _ = 4*(mass (a*m)*mass (a*m))*(mass (b*n)*mass (b*n)) := by grind
    _ ≤ 4*(65536*(a*m))*(65536*(b*n)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (sq_le _)) (sq_le _)
    _ = 65536*65536*(2*(2*(a*n)*(b*m))) := by grind
    _ ≤ 65536*65536*((a*n)*(a*n)+(b*m)*(b*m)+2*(a*n)*(b*m)) := by
      apply Nat.mul_le_mul_left
      have := two_prod (a*n) (b*m)
      omega
    _ = _ := by grind

theorem cauchy (a b m n : Nat) :
    mass (a*m) + mass (b*n) ≤ mass ((a+b)*(m+n)) := by
  apply below
  calc
    _ = mass (a*m)*mass (a*m) + mass (b*n)*mass (b*n) +
      2*mass (a*m)*mass (b*n) := by grind
    _ ≤ 65536*(a*m)+65536*(b*n)+65536*(a*n+b*m) :=
      Nat.add_le_add (Nat.add_le_add (sq_le _) (sq_le _)) (cross a b m n)
    _ = _ := by grind

theorem sum_near (x y : Nat) : mass (x+y) ≤ mass x+mass y+1 := by
  have h : mass (x+y)+1 ≤ (mass x+1)+(mass y+1) := by
    have hlt : mass (x+y)*mass (x+y) <
        ((mass x+1)+(mass y+1))*((mass x+1)+(mass y+1)) := by
      have hx := lt_sq x
      have hy := lt_sq y
      have hz := sq_le (x+y)
      rw [Nat.add_mul, Nat.mul_add (mass x+1), Nat.mul_add (mass y+1)]
      omega
    by_cases pos : mass (x+y)+1 ≤ (mass x+1)+(mass y+1)
    · exact pos
    have := Nat.mul_self_le_mul_self
      (show (mass x+1)+(mass y+1) ≤ mass (x+y) by omega)
    omega
  omega

theorem unequal (x y : Nat) (h : mass x ≤ mass y) :
    2*mass (x+y) ≤ mass x+2*mass y+3 := by
  have aux (a b : Nat) (le : a ≤ b) :
      4*(a*a+b*b) ≤ (a+2*b)*(a+2*b) := by
    have : a*a ≤ a*b := Nat.mul_le_mul_left _ le
    have eq : (a+2*b)*(a+2*b) = a*a+4*(a*b)+4*(b*b) := by grind
    omega
  have bound : 2*mass (x+y) ≤ (mass x+1)+2*(mass y+1) := by
    apply square_mono
    rw [Nat.mul_mul_mul_comm]
    apply Nat.le_trans _ (aux (mass x+1) (mass y+1) (by omega))
    have sx := lt_sq x
    have sy := lt_sq y
    have sz := sq_le (x+y)
    omega
  omega

end Interval.Retention
