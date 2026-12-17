module

public import Sorting.Pooling.FineGrid

@[expose] public section

/-!
# Posting simultaneous offers for both sides of a comparison
-/

namespace Sorting.Pooling.Fold
open Finset

noncomputable section


open scoped Classical

def center {h : ℝ} {j : ℕ} (p : Label h j) := p.2.2.1.x
variable {Z h : ℝ} {j R K : ℕ} {s : Setup Z h} {n : Noise h} {p : Label h j}
  {w : Label h (j+1) → ℝ} {z : Span}

structure Offers (s : Setup Z h) (n : Noise h) (p : Label h j) (w : Label h (j+1) → ℝ)
    (z : Span) (K : ℕ) where
  tag : Bool → ℕ → Label h (j+1)
  wins : Bool → ℕ → Prop
  valid : ∀ b i, wins b i → ∃ e ∈ n.points, near z K (center p) i e ∧ tag b i = s.next j p (b,e)
  unit : ∀ b i, In01 (offerValue (tag b) (wins b) w i)
  mean_le : ∀ b, 2*prob*s.expected n j p w b ≤ mean K (offerValue (tag b) (wins b) w)

theorem offers (s : Setup Z h) (l : Located z R (center p)) (v : FullNoise R K n)
    (hw : ∀ d, In01 (w d)) : Nonempty (Offers s n p w z K) := by
  have h (b : Bool) := winning_tag n.points (fun e => s.next j p (b,e))
    (s.next j p (b,0)) w (near z K (center p))
  choose tag wins ht hb using h
  have he (b i) : In01 (offerValue (tag b) (wins b) w i) := by
    unfold offerValue
    split
    · exact hw _
    exact ⟨le_rfl,zero_le_one⟩
  exact ⟨⟨tag,wins,ht,he,fun b =>
    l.dominates v (fun i => (he b i).1) (fun e hm i hi => hb b i e hm hi)⟩⟩

theorem expected_unit (s : Setup Z h) (n : Noise h) (p : Label h j)
    (hw : ∀ d, In01 (w d)) (b : Bool) : In01 (s.expected n j p w b) :=
  average_unit (fun _ _ => hw _)

def shift (a : ℝ) (A : Bool → ℝ) := Real.log 2*a*prob*(A true-A false)
def worth (A : Bool → ℝ) := prob*(A true+A false)
def desired (ν : ℝ) (y : Span) := y.mid+ν*y.len/2

theorem shift_le {a : ℝ} {A : Bool → ℝ} (ha : 0 ≤ a) (hA : ∀ b, In01 (A b)) :
    |shift a A| ≤ a := by
  have hd : |A true-A false| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [(hA true).1,(hA true).2,(hA false).1,(hA false).2]
  rw [shift,abs_mul,abs_of_nonneg (mul_nonneg (mul_nonneg ln_positive.le ha) prob_pos.le)]
  exact (mul_le_of_le_one_right (mul_nonneg (mul_nonneg ln_positive.le ha) prob_pos.le) hd).trans
    ((mul_le_of_le_one_right (mul_nonneg ln_positive.le ha) prob_le).trans
      (mul_le_of_le_one_left ha Box.ln2_le))

theorem shift_balance (a : ℝ) (A : Bool → ℝ) (b : Bool) :
    sign b*shift a A = Real.log 2*a*(2*prob*A b-worth A) := by
  cases b <;> simp only [sign_neg,sign_pos,shift,worth] <;> ring

namespace Offers
variable (o : Offers s n p w z K)

def bid (b : Bool) := offerValue (o.tag b) (o.wins b) w

variable {I : Type} (u : Finset I) (b : I → Bool)

def winsAt (k : ℕ) := u.filter fun i => o.wins (b i) k
def avg (k : ℕ) := (∑ i ∈ u, o.bid (b i) k)/u.card

theorem winners (k : ℕ) :
    ∑ i ∈ o.winsAt u b k, w (o.tag (b i) k) = ∑ i ∈ u, o.bid (b i) k := by
  rw [winsAt,sum_filter]
  rfl

theorem avg_unit (k : ℕ) : In01 (o.avg u b k) := by
  by_cases he : u.Nonempty
  · have hp := Nat.cast_pos (α := ℝ) |>.mpr he.card_pos
    exact ⟨div_nonneg (sum_nonneg fun _ _ => (o.unit _ _).1) hp.le,
      (div_le_one hp).mpr (by simpa only [mul_one,bid] using
        (sum_le_size (s := u) (fun i _ => (o.unit (b i) k).2)))⟩
  rw [not_nonempty_iff_eq_empty.mp he]
  simp [avg,In01]

theorem avg_sum {u : Finset I} (hu : u.Nonempty) (b : I → Bool) (k : ℕ) :
    u.card*o.avg u b k = ∑ i ∈ u, o.bid (b i) k :=
  mul_div_cancel₀ _ (Nat.cast_pos (α := ℝ) |>.mpr hu.card_pos).ne'

theorem avg_mean {u : Finset I} (hu : u.Nonempty) (b : I → Bool) :
    ∑ i ∈ u, 2*prob*s.expected n j p w (b i) ≤ u.card*mean K (o.avg u b) := by
  apply le_trans (sum_le_sum (fun i _ => o.mean_le (b i)) (s := u))
  rw [←mean.mul]
  simp only [mean,←sum_div,o.avg_sum hu]
  rw [sum_comm]
  exact le_rfl

end Offers

end
end Sorting.Pooling.Fold
