module

public import Convolution.Ultra.Step

@[expose] public section
set_option autoImplicit false

/-! Accounting over the digit stream. Every failure permanently
loses a cut. With at least eight to the dimension leaves the total
fallback charge fits in the input sweep. -/

namespace MSSC.Ultra
open Heavy

def charges (q : Digit) (r : Rows) (t i : Nat) :=
  bill (q.node t i) (q.before r t i)

theorem total_price {q : Digit} {r : Rows} {t u : Nat}
    (h : q.w=2^t*u) (ht : 3*q.n ≤ t)
    (hv : volume q.n r ≤ 3^q.n) :
    mass (List.range (2^t)) (charges q r t) ≤ 2^q.n*q.w*2 := by
  have e (i) : (q.node t i).w = u := by
    simpa using Digit.node_width h (Nat.le_refl t) i
  have d : 3^q.n*3^q.n ≤ 2^q.n*2^t := by
    apply Nat.le_trans _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) ht))
    rw [Nat.pow_mul,← Nat.mul_pow,← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  have f : mass (List.range (2^t)) (q.lost r t)*(3^q.n*u) ≤ 2^q.n*q.w := by
    have g := q.spent r t (2^t)
    rw [h,← Nat.mul_assoc,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) d)
  unfold charges
  simp only [bill,Digit.node_dim,e,mass_add,mass_const,List.length_range,mass_mul_right]
  rw [Nat.mul_left_comm (2^t),← h, Nat.mul_two]
  exact Nat.add_le_add_left f _

variable {I A : Type} [Model A] {n t u : I → Nat} {x : I → A}
    {q : I → Digit} {r : I → Rows}

theorem stream_cost (h : DigitTree n x q t u) (ht : ∀ i, 3*(q i).n ≤ t i)
    (hr : Ready q r) :
    Within n (fun i => mass (List.range (2^t i)) (fun j =>
        charges (q i) (r i) (t i) j + bits j)) (traffic q) := by
  have c := h.layer_count.factor h.height.pow2.small.bits_nat
  apply (((Within.refl _ _).factor (.const 2)).add c).mono
  intro i
  rw [mass_add]
  apply Nat.add_le_add (total_price (h.size i) (ht i) (hr.count i))
  have e := mass_bound (xs:=List.range (2^t i)) (f:=bits)
    (fun _ hj => bits_mono (Nat.le_of_lt (List.mem_range.mp hj)))
  rwa [List.length_range] at e

end MSSC.Ultra
