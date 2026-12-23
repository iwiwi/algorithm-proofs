module

public import Fast.Reciprocal

@[expose] public section
namespace Fast.Arith
open Inv Inv.RAM

def prec (a : Inv.Scale) (y : ℕ) := P a - shift a y
def estimate (a : Inv.Scale) (x y : ℕ) := x * approx a (norm a y) 4 / 2^prec a y
def correct (x y q : ℕ) := q + (1-(if x < (q+1)*y then 1 else 0))

variable {a : Inv.Scale} {x y q i d r p : ℕ}

theorem scaled (h : Accurate a (norm a y) a.w r) (hx : x < 2^a.w) :
    y*r ≤ 2^prec a y ∧ x*(2^prec a y-y*r) < 2^prec a y := by
  have hp : 0 < 2^shift a y := Nat.pow_pos (by decide)
  have he : F a = 2^prec a y * 2^shift a y := by
    rw [← pow_add,prec,Nat.sub_add_cancel (show shift a y ≤ P a by unfold shift P; omega)]
    rfl
  have hn : norm a y*r=y*r*2^shift a y := by rw [norm,mul_right_comm]
  constructor
  · apply Nat.le_of_mul_le_mul_right _ hp
    rw [← he,← hn]
    exact h.under
  apply lt_of_mul_lt_mul_right _ hp.le
  rw [Nat.mul_assoc, Nat.sub_mul,← he,← hn,mul_comm]
  have hh : x < 2^(a.w+1) := hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  by_cases ht : F a-norm a y*r=0
  · rw [ht,zero_mul]; exact fp _
  exact (Nat.mul_lt_mul_of_pos_left hh (Nat.pos_of_ne_zero ht)).trans_le h.error

theorem divide_interval (hp : 0 < p) (hy : 0 < y)
    (h : y*r ≤ p) (hx : x*(p-y*r) < p) :
    let q := x*r/p
    q*y ≤ x ∧ x < (q+2)*y := by
  let q := x*r/p
  have e : x*p = q*y*p + (x*r%p)*y + x*(p-y*r) := by
    calc
      _ = x*(y*r+(p-y*r)) := by rw [Nat.add_sub_of_le h]
      _ = x*r*y + x*(p-y*r) := by ring
      _ = (p*q+x*r%p)*y+x*(p-y*r) := by rw [show p*q+x*r%p=x*r from Nat.div_add_mod _ _]
      _ = _ := by ring
  have hu := Nat.mul_lt_mul_of_pos_right (Nat.mod_lt (x*r) hp) hy
  have hh : p ≤ p*y := Nat.le_mul_of_pos_right _ hy
  constructor
  · apply Nat.le_of_mul_le_mul_right _ hp
    change q*y*p ≤ _
    omega
  apply lt_of_mul_lt_mul_right _ hp.le
  change x*p < (q+2)*y*p
  rw [show (q+2)*y*p = q*y*p + 2*(p*y) by ring]
  omega

theorem correct_eq (hl : q*y ≤ x) (hh : x < (q+2)*y) : correct x y q = x/y := by
  unfold correct
  split
  · rename_i e
    rw [show q+(1-1)=q by omega]
    exact (Nat.div_eq_of_lt_le hl e).symm
  rename_i e
  change q+1=x/y
  exact (Nat.div_eq_of_lt_le (Nat.le_of_not_gt e) hh).symm

theorem estimate_limits (hx : x < 2^a.w) (hy : y < 2^a.w) (hp : 0 < y) :
    estimate a x y*y ≤ x ∧ x < (estimate a x y+2)*y := by
  have t := scaled (four_steps (normal_of hp hy)) hx
  exact divide_interval (Nat.pow_pos (by decide)) hp t.1 t.2

theorem quotient (hx : x < 2^a.w) (hy : y < 2^a.w) (hp : 0 < y) :
    correct x y (estimate a x y)=x/y := by
  have t := estimate_limits hx hy hp
  exact correct_eq t.1 t.2

theorem approx_le (h : Normal a d) (i : ℕ) : approx a d i ≤ F a := by
  have le (r : ℕ) (hr : d*r ≤ F a) : r ≤ F a :=
    (Nat.le_mul_of_pos_left _ h.pos).trans hr
  induction i with
  | zero => exact le _ (seed_estimate h).under
  | succ i ih =>
    rw [approx,refineRecip]
    apply Nat.div_le_of_le_mul
    generalize approx a d i = r at *
    have he := Nat.le_mul_of_pos_left r h.pos
    by_cases hh : d*r ≤ 2*F a
    · have e : 2*F a-d*r ≤ 2*F a-r := by omega
      apply (Nat.mul_le_mul_left r e).trans
      have h1 := Nat.sub_add_cancel ih
      have h2 : 2*F a-r = (F a-r)+F a := by omega
      rw [h2]
      nlinarith [Nat.zero_le ((F a-r)*(F a-r))]
    rw [Nat.sub_eq_zero_of_le (by omega),mul_zero]
    omega

end Fast.Arith
