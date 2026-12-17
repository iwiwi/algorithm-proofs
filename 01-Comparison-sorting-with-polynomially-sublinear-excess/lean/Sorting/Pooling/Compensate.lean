module

public import Sorting.Pooling.Update

@[expose] public section

/-!
# Cancellation of the arbitrary sequence of signs against the pivot search
-/

namespace Sorting.Pooling.Gear
open Finset

noncomputable section


open Fold
open Jitter (node clip Fine slope)
variable {I : Type} {B h Z ν : ℝ} {j k : ℕ} {d : ℕ} {p : Label h j}
  {s : Setup Z h} {z t : Span} {r : Rig B h} {w : Label h (j+1) → ℝ}
  {u : Finset I} {y : I → Span} {b : I → Bool}

def slopes (u : Finset I) (y : I → Span) (b : I → Bool) := ∑ i ∈ u, slope (y i) (b i)
def totalPrice (r : Rig B h) (u : Finset I) := Real.log 2*r.price*u.card
def cut (y : I → Span) (b : I → Bool) (t : Span) (i : I) := clip (y i) t (b i)

theorem tiltable (hu : u.card = r.m) (b : I → Bool)
    (o : Offers s r.n p w z r.K)
    (hy : ∀ i ∈ u, Across B ν z (y i)) (hz : (r.R:ℝ)*z.len ≤ 4871/10000) :
    Jitter.Tiltable z r.K r.A (totalPrice r u) (slopes u y b) (o.avg u b) := by
  have hp := r.price_p
  have hl := ln_positive
  refine ⟨Nat.cast_pos.mp r.K_pos,by unfold totalPrice;positivity,?_,?_,r.small,
    fun i _ => o.avg_unit u b i⟩
  · rw [totalPrice,hu]
    exact (mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_left hp.le Box.ln2_le).trans r.price_le) (Nat.cast_nonneg _)).trans r.pay
  · have ht := sum_le_size (s := u) (fun i hi => (hy i hi).slope_cap (b i))
    have he := (abs_sum_le_sum_abs _ _).trans ht
    rw [hu] at he
    apply (mul_le_mul he (r.short_slot hz).1 z.pos.le (by positivity)).trans
    rw [mul_one_div,div_le_iff₀ r.R_pos,mul_comm]
    exact r.tilt

theorem ordinary (r : Rig B h) {v : ℝ} {A : Bool → ℝ} (b : I → Bool)
    (hy : ∀ i ∈ u, Across B (shift r.price A) z (y i)) (ht : Precise B v z t) :
    ((u.card:ℝ)+bill B y (cut y b t) u-u.card*(B/12500))*Real.log 2 ≤
      slopes u y b*(v-z.mid)+
      Real.log 2*r.price*((∑ i ∈ u, 2*prob*A (b i))-u.card*worth A) := by
  have he := sum_le_sum (s := u) (fun i hi => (hy i hi).cost ht (b i))
  simp only [shift_balance,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,
    ←sum_mul,←mul_sum,mul_one] at he
  unfold bill cut slopes
  rw [sum_sub_distrib,←mul_sum]
  exact he

theorem compensate (hu : u.card = r.m) (o : Offers s r.n p w z r.K)
    (hy : ∀ i ∈ u, Across B (bias r s w p) z (y i)) (hz : (r.R:ℝ)*z.len ≤ 4871/10000)
    (hf : Fine z r.K r.A (totalPrice r u) (slopes u y b) (o.avg u b) k t d) :
    (u.card:ℝ)+bill B y (cut y b t) u + ((d:ℝ)+lg t.len-lg z.len) ≤
      u.card*(B/12500)+r.price*((∑ i ∈ o.winsAt u b k, w (o.tag (b i) k))-
        u.card*value w (s.route r.n j p)) := by
  have hh := ordinary r b hy (precise hz hf)
  have hn := card_pos.mp (hu.symm ▸ r.mp : 0 < u.card)
  have he := mul_le_mul_of_nonneg_left (o.avg_mean hn b) (mul_pos ln_positive r.price_p).le
  have ha := hf.charge
  rw [s.route_price,o.winners,← o.avg_sum hn]
  unfold totalPrice at ha
  unfold worth at hh
  apply (mul_le_mul_iff_of_pos_right ln_positive).mp
  linarith only [hh,he,ha]

end
end Sorting.Pooling.Gear
