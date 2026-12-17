module

public import Sorting.Steady
public import Sorting.FineRoot
public import Sorting.ChainSaving

@[expose] public section
set_option exponentiation.threshold 5000

/-!
# A power bound with constant one for every input size
-/

namespace Sorting
noncomputable section

namespace Fixed

def delta : ℝ := 1/10^36

theorem delta_pos : 0 < delta := by unfold delta;positivity
theorem delta_lt : delta < 1 := by norm_num [delta]

open Stock

def gridExponent : ℕ := 10^9

theorem start_small : Steady.params.start ≤ 10^100 := by
  have hg : 1/gain ≤ (10:ℝ)^100 := by
    rw [div_le_iff₀ gain_p,gain]
    have he := mul_le_mul_of_nonneg_left base_lb (by positivity : 0 ≤ (10:ℝ)^100)
    linarith only [he]
  apply max_le (by decide)
  apply max_le (Nat.ceil_le.mpr ?_)
  · apply max_le (Nat.ceil_le.mpr ?_) (Nat.ceil_le.mpr ?_)
    · rw [Nat.cast_pow,Nat.cast_ofNat];exact hg
    · change (1000:ℝ) ≤ ↑((10:ℕ)^100)
      rw [Nat.cast_pow,Nat.cast_ofNat];norm_num
  · change 1/(1/(1000:ℝ)) ≤ ↑((10:ℕ)^100)
    rw [Nat.cast_pow,Nat.cast_ofNat];norm_num

variable {n j : ℕ} {s : Finset (Fin n)} {P : Promise n}

theorem large_aux {m : ℕ} (hm : 10^100 ≤ m) (hs : Known P s) (hj : j = n-s.card)
    (h : m^(gridExponent*12) ≤ j) :
    CanSort P (ent n - ent s.card + (j:ℝ)^(1-delta)) := by
  have hp : 0 < j := (Nat.pow_pos (lt_of_lt_of_le (by decide : 0 < (10:ℕ)^100) hm)).trans_le h
  obtain ⟨ht,hx,hy⟩ := root_bounds (by decide : 0 < gridExponent*12) h
  let q := Steady.params.plan (a := gridExponent) (by decide) (by decide) (start_small.trans (hm.trans ht))
  have hx' : q.X^12 ≤ j := by rw [pow_mul] at hx;exact hx
  have hh : Flex.theta ≤ q.θ := by
    change Flex.theta ≤ (gridExponent:ℝ)⁻¹
    norm_num [Flex.theta,gridExponent]
  apply (Plan.fine_insert (q := q) Flex.tp hh Steady.round hs hj hx').mono (fun _ e => e)
  apply add_le_add le_rfl
  rw [q.X_eq,Nat.cast_pow]
  apply Fine.rate (a := gridExponent) _ hp hy (by decide) delta_pos.le
  · norm_num [Flex.theta,gridExponent]
  · norm_num [Flex.theta,gridExponent,delta]
  · exact_mod_cast hm.trans ht

theorem small_size (hs : Known P s) (hj : j = n-s.card)
    (h : j ≤ (10^100:ℕ)^(gridExponent*12)) :
    CanSort P (ent n - ent s.card + (j:ℝ)^(1-delta)) := by
  apply (paired hs hj).mono (fun _ hp => hp)
  apply add_le_add le_rfl
  rcases le_or_gt j 1 with he|he
  · rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · simp [Real.zero_rpow (sub_pos.mpr delta_lt).ne']
    · simp
  have hpos : 0 < (j:ℝ) := Nat.cast_pos.mpr (by omega)
  have hv : (j:ℝ)^delta ≤ 9/8 := by
    rw [← pow_mul] at h
    apply le_trans (Real.rpow_le_rpow hpos.le
      (show (j:ℝ) ≤ (10:ℝ)^(100*(gridExponent*12)) by exact_mod_cast h) delta_pos.le)
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 10)]
    apply le_trans _ TwoInsert.twentieth
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    norm_num [gridExponent,delta]
  apply le_trans (b := 8*(j:ℝ)/9)
  · have hw : (j:ℝ) ≤ 3*↑(j/2:ℕ) := by exact_mod_cast (show j ≤ 3*(j/2) by omega)
    linarith only [hw]
  rw [Real.rpow_sub hpos,Real.rpow_one,le_div_iff₀ (Real.rpow_pos_of_pos hpos _)]
  linarith only [mul_le_mul_of_nonneg_right hv hpos.le]

end Fixed

theorem extend_one {n j : ℕ} {s : Finset (Fin n)} {P : Promise n}
    (hs : Known P s) (hj : j = n-s.card) :
    CanSort P (ent n - ent s.card + (j:ℝ)^(1-Fixed.delta)) :=
  (le_total j _).elim (Fixed.small_size hs hj) (Fixed.large_aux le_rfl hs hj)

theorem Fixed.all_sizes (n : ℕ) :
    CanSort (n := n) (fun _ => True) (ent n + (n:ℝ)^(1-Fixed.delta)) := by
  have ht := extend_one (known_empty (n := n) (fun _ => True)) (j := n) (by simp)
  rw [Finset.card_empty,ent_zero,sub_zero] at ht
  exact ht


/-- The all-size statement, with no hidden constant or threshold. -/
theorem uniform_sort (n : ℕ) :
    ∃ t : SortTree n, (∀ r, t.run (answer r) = r) ∧
      (t.height : ℝ) ≤ Real.logb 2 (n.factorial:ℝ) + (n:ℝ)^(1-1/10^36 : ℝ) :=
  (Fixed.all_sizes n).uniform

theorem uniform_excess (n : ℕ) :
    (D n:ℝ) ≤ (n:ℝ)^(1-1/10^36 : ℝ) := excess_le (Fixed.all_sizes n)

theorem power_saving : PowerSaving := by
  refine ⟨Fixed.delta,1,0,Fixed.delta_pos,Fixed.delta_lt,zero_lt_one,fun n _ => ?_⟩
  rw [one_mul]
  exact uniform_excess n

end
end Sorting
