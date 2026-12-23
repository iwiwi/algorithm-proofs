module

public import Convolution.Reserve.Tails

@[expose] public section
set_option autoImplicit false

/-! Every profile has few assignments or admits at least one active
pattern with sufficient volume. All ten tests can be made independently. -/

namespace MSSC.Reserve

def winning (p : Pattern) (i j k : Nat) : Prop :=
  let n := i+j+k
  let w := p.data
  (w.a+w.x)*p.reps n ≤ i ∧ (w.b+w.x)*p.reps n ≤ j ∧ (w.a+w.z)*p.reps n ≤ k ∧
  ways i j k * 1000000^n ≤ w.growth^n

instance (p : Pattern) (i j k : Nat) : Decidable (winning p i j k) := by
  unfold winning; infer_instance

theorem central {i j k n : Nat} (he : i+j+k=n)
    (hi : 197*n ≤ 1000*i) (hj : 3331*n ≤ 10000*j) (hk : 2450*n ≤ 10000*k) :
    winning .central i j k := by
  unfold winning
  rw [he]
  have h : 2198*(n/2198) ≤ n := Nat.mul_div_le ..
  refine ⟨?_,?_,?_,?_⟩
  · change (261+163)*(n/2198) ≤ i; omega
  · change (569+163)*(n/2198) ≤ j; omega
  · change (261+265)*(n/2198) ≤ k; omega
  · have e := ways_le i j k
    rw [he] at e
    apply Nat.le_trans (Nat.mul_le_mul_right _ e)
    rw [← Nat.mul_pow]
    exact Nat.le_refl _

theorem adjacent {i j k n : Nat} (he : i+j+k=n)
    (hi : 197*n ≤ 1000*i) (hj : 3323*n ≤ 10000*j) (hk : 3338*n ≤ 10000*k) :
    winning .adjacent i j k := by
  unfold winning
  rw [he]
  have h : 3344*(n/3344) ≤ n := Nat.mul_div_le ..
  refine ⟨?_,?_,?_,?_⟩
  · change (398+248)*(n/3344) ≤ i; omega
  · change (863+248)*(n/3344) ≤ j; omega
  · change (398+402)*(n/3344) ≤ k; omega
  · have e := ways_top i j k
    rw [he] at e
    exact Nat.le_trans (Nat.mul_le_mul_right _ e)
      (tail_bound adjacent_check (by omega) (.inr ⟨by omega,by decide⟩))

theorem middle {i j k n : Nat} (he : i+j+k=n)
    (hi : 197*n ≤ 1000*i) (hj : 3317*n ≤ 10000*j) (hk : 3354*n ≤ 10000*k) :
    winning .middle i j k := by
  unfold winning
  rw [he]
  have h : 3425*(n/3425) ≤ n := Nat.mul_div_le ..
  refine ⟨?_,?_,?_,?_⟩
  · change (408+254)*(n/3425) ≤ i; omega
  · change (882+254)*(n/3425) ≤ j; omega
  · change (408+412)*(n/3425) ≤ k; omega
  · have e := ways_top i j k
    rw [he] at e
    exact Nat.le_trans (Nat.mul_le_mul_right _ e)
      (tail_bound middle_check (by omega) (.inr ⟨by omega,by decide⟩))

theorem near {i j k n : Nat} (he : i+j+k=n)
    (hi : 197*n ≤ 1000*i) (hj : 3296*n ≤ 10000*j) (hk : 3366*n ≤ 10000*k) :
    winning .near i j k := by
  unfold winning
  rw [he]
  have h : 3183*(n/3183) ≤ n := Nat.mul_div_le ..
  refine ⟨?_,?_,?_,?_⟩
  · change (381+236)*(n/3183) ≤ i; omega
  · change (813+236)*(n/3183) ≤ j; omega
  · change (381+382)*(n/3183) ≤ k; omega
  · have e := ways_top i j k
    rw [he] at e
    exact Nat.le_trans (Nat.mul_le_mul_right _ e)
      (tail_bound near_check (by omega) (.inr ⟨by omega,by decide⟩))

theorem upper {i j k n : Nat} (he : i+j+k=n)
    (hi : 197*n ≤ 1000*i) (hj : 3210*n ≤ 10000*j) (hk : 3408*n ≤ 10000*k) :
    winning .upper i j k := by
  unfold winning
  rw [he]
  have h : 2673*(n/2673) ≤ n := Nat.mul_div_le ..
  refine ⟨?_,?_,?_,?_⟩
  · change (326+198)*(n/2673) ≤ i; omega
  · change (660+198)*(n/2673) ≤ j; omega
  · change (326+319)*(n/2673) ≤ k; omega
  · have e := ways_top i j k
    rw [he] at e
    exact Nat.le_trans (Nat.mul_le_mul_right _ e)
      (tail_bound upper_check (by omega) (.inr ⟨by omega,by decide⟩))

theorem high {i j k n : Nat} (he : i+j+k=n)
    (hi : 197*n ≤ 1000*i) (hj : 307*n ≤ 1000*j) (hk : 354*n ≤ 1000*k) :
    winning .high i j k := by
  unfold winning
  rw [he]
  have h : 310*(n/310) ≤ n := Nat.mul_div_le ..
  refine ⟨?_,?_,?_,?_⟩
  · change (38+23)*(n/310) ≤ i; omega
  · change (72+23)*(n/310) ≤ j; omega
  · change (38+40)*(n/310) ≤ k; omega
  · have e := ways_top i j k
    rw [he] at e
    exact Nat.le_trans (Nat.mul_le_mul_right _ e)
      (tail_bound high_check (by omega) (.inr ⟨by omega,by decide⟩))

theorem higher {i j k n : Nat} (he : i+j+k=n)
    (hi : 197*n ≤ 1000*i) (hj : 270*n ≤ 1000*j) (hk : 386*n ≤ 1000*k) :
    winning .higher i j k := by
  unfold winning
  rw [he]
  have h : 82*(n/82) ≤ n := Nat.mul_div_le ..
  refine ⟨?_,?_,?_,?_⟩
  · change (10+6)*(n/82) ≤ i; omega
  · change (16+6)*(n/82) ≤ j; omega
  · change (10+14)*(n/82) ≤ k; omega
  · have e := ways_top i j k
    rw [he] at e
    exact Nat.le_trans (Nat.mul_le_mul_right _ e)
      (tail_bound higher_check (by omega) (.inr ⟨by omega,by decide⟩))

theorem last {i j k n : Nat} (he : i+j+k=n)
    (hi : 197*n ≤ 1000*i) (hj : 256*n ≤ 1000*j) (hk : 460*n ≤ 1000*k) :
    winning .last i j k := by
  unfold winning
  rw [he]
  have h : 55*(n/55) ≤ n := Nat.mul_div_le ..
  refine ⟨?_,?_,?_,?_⟩
  · change (7+3)*(n/55) ≤ i; omega
  · change (11+3)*(n/55) ≤ j; omega
  · change (7+11)*(n/55) ≤ k; omega
  · have e := ways_top i j k
    rw [he] at e
    exact Nat.le_trans (Nat.mul_le_mul_right _ e)
      (tail_bound last_check (by omega) (.inr ⟨by omega,by decide⟩))

theorem low {i j k n : Nat} (he : i+j+k=n)
    (hi : 197*n ≤ 1000*i) (hj : 377*n ≤ 1000*j) (hk : 190*n ≤ 1000*k) (ht : 200*k ≤ 49*n) :
    winning .low i j k := by
  unfold winning
  rw [he]
  have h : 153*(n/153) ≤ n := Nat.mul_div_le ..
  refine ⟨?_,?_,?_,?_⟩
  · change (18+12)*(n/153) ≤ i; omega
  · change (45+12)*(n/153) ≤ j; omega
  · change (18+11)*(n/153) ≤ k; omega
  · have e := ways_top i j k
    rw [he] at e
    exact Nat.le_trans (Nat.mul_le_mul_right _ e)
      (tail_bound low_check (by omega) (.inl ⟨by omega,by decide⟩))

theorem rare {i j k n : Nat} (he : i+j+k=n)
    (hi : 190*n ≤ 1000*i) (hj : 315*n ≤ 1000*j) (hk : 315*n ≤ 1000*k) (ht : 1000*i ≤ 197*n) :
    winning .rare i j k := by
  unfold winning
  rw [he]
  have h : 55*(n/55) ≤ n := Nat.mul_div_le ..
  refine ⟨?_,?_,?_,?_⟩
  · change (7+3)*(n/55) ≤ i; omega
  · change (14+3)*(n/55) ≤ j; omega
  · change (7+6)*(n/55) ≤ k; omega
  · rw [ways_rotate]
    have e := ways_top j k i
    rw [show j+k+i=n by omega] at e
    exact Nat.le_trans (Nat.mul_le_mul_right _ e)
      (tail_bound rare_check (by omega) (.inl ⟨by omega,by decide⟩))

theorem regions {i j k n : Nat} (he : i+j+k=n) (hij : i ≤ j) :
    ways i j k ≤ passWork n * passes n ∨ ∃ p, winning p i j k := by
  by_cases hi : 100*i ≤ 19*n
  · left; rw [ways_rotate]; exact thin (by omega) (.inl hi)
  by_cases hk : 100*k ≤ 19*n ∨ 61*n ≤ 125*k
  · exact .inl (thin he hk)
  by_cases hj : 61*n ≤ 125*j
  · left; rw [ways_swap,ways_rotate]; exact thin (by omega) (.inr hj)
  right
  by_cases hr : 1000*i ≤ 197*n
  · exact ⟨.rare,rare he (by omega) (by omega) (by omega) hr⟩
  by_cases hl : 200*k ≤ 49*n
  · exact ⟨.low,low he (by omega) (by omega) (by omega) hl⟩
  by_cases h0 : 3331*n ≤ 10000*j
  · exact ⟨.central,central he (by omega) h0 (by omega)⟩
  by_cases h1 : 3323*n ≤ 10000*j
  · exact ⟨.adjacent,adjacent he (by omega) h1 (by omega)⟩
  by_cases h2 : 3317*n ≤ 10000*j
  · exact ⟨.middle,middle he (by omega) h2 (by omega)⟩
  by_cases h3 : 3296*n ≤ 10000*j
  · exact ⟨.near,near he (by omega) h3 (by omega)⟩
  by_cases h4 : 3210*n ≤ 10000*j
  · exact ⟨.upper,upper he (by omega) h4 (by omega)⟩
  by_cases hh : 307*n ≤ 1000*j
  · exact ⟨.high,high he (by omega) hh (by omega)⟩
  by_cases ht : 270*n ≤ 1000*j
  · exact ⟨.higher,higher he (by omega) ht (by omega)⟩
  exact ⟨.last,last he (by omega) (by omega) (by omega)⟩

end MSSC.Reserve
