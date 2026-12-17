module

public import Sorting.Reduction

@[expose] public section

/-!
# Choosing the grid exponent separately from the price exponent

Large enough populations allow a polynomial grid X = t^a even when
the desired price exponent θ is much smaller than 1/a. A general
allowance then has start price X^(-θ). This avoids losing a whole
bit on inputs just below a rounding threshold of the grid parameter.
-/

namespace Sorting
noncomputable section

variable {c : Params} {θ L : ℝ} {n j : ℕ} {s : Scale c}

def Scale.fractional (s : Scale c) (ht : 0 < θ) (hs : θ ≤ s.θ)
    (hc : ContinuousRound c θ) : s.Allowance where
  value L := (s.cut/L)^θ
  pos h := Real.rpow_pos_of_pos (div_pos s.cp h) _
  anti h e := Real.rpow_le_rpow (div_nonneg s.cp.le (h.le.trans e))
    (div_le_div_of_nonneg_left s.cp.le h e) ht.le
  finish h e := Real.one_le_rpow ((one_le_div h).mpr e) ht.le
  localRound := by
    intro L hl hn
    have hp := s.cp.trans_le hl
    have he : (s.cut/L)^θ ≤ 1 :=
      Real.rpow_le_one (div_pos s.cp hp).le ((div_le_one hp).mpr hl) ht.le
    have hh : s.b L ≤ c.rate*(s.cut/L)^θ :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge
        (div_pos s.cp hp) ((div_le_one hp).mpr hl) hs) c.rate_pos.le
    refine ⟨c,θ,1,hc,s.w_min.trans (s.wc.trans hl),he,he,?_,
      (b_min_X hp hn).trans hh,
      (progress hp hn).trans (mul_le_mul_of_nonneg_left hh c.gain_pos.le),?_⟩
    · exact (one_div_le_one_div_of_le (pow_pos (s.bp hp) _)
        (pow_le_pow_left₀ (s.bp hp).le hh _)).trans (enough hp hn)
    · intro z hz
      rw [← Real.mul_rpow (div_pos s.cp hp).le (div_pos hp hz).le,
        div_mul_div_cancel₀ hp.ne']

theorem Scale.fractional_start (ht : 0 < θ) (hs : θ ≤ s.θ)
    (hc : ContinuousRound c θ) :
    (s.fractional ht hs hc).value s.N = 1/(s.X:ℝ)^θ := by
  change (s.cut/s.N)^θ = _
  have hx := s.Xp
  have hv := s.cp
  rw [s.N_eq,show s.cut / ((s.X:ℝ)*s.cut) = 1/(s.X:ℝ) by field_simp,
    Real.div_rpow (by norm_num) hx.le,Real.one_rpow]

namespace Plan
variable {q : Plan c}

theorem fine (ht : 0 < θ) (hs : θ ≤ q.θ) (hc : ContinuousRound c θ) :
    BatchBound q.batchSize q.threshold (1/(q.X:ℝ)^θ+1/q.t) := by
  intro n r u P b h hm hd hr cont
  have hN : (q.threshold:ℝ) ≤ (r.card:ℝ) + 1 :=
    (Nat.cast_le.mpr h).trans (le_add_of_nonneg_right zero_le_one)
  let s := q.scale _ hN
  have hp : (0:ℝ) < q.t := by exact_mod_cast q.tp
  have hNs : s.N = r.card + (1:ℝ) := by
    change ((q.X^3:ℕ):ℝ) * (((r.card:ℝ)+1) / ((q.X^3:ℕ):ℝ)) = _
    rw [mul_div_cancel₀ _ (Nat.cast_pos.mpr (Nat.pow_pos q.xp)).ne']
  have hsp : s.spare ≤ (q.batchSize:ℝ)/q.t := by
    rw [le_div_iff₀ hp,Scale.spare]
    unfold Cell
    rw [Fintype.card_prod,Fintype.card_fin]
    change ((((q.X^3+1)*(q.X^3+1):ℕ):ℝ) * ((q.X:ℝ)*2)) * q.t ≤ (q.batchSize:ℝ)
    exact_mod_cast q.cell_cost
  let w := s.fractional ht hs hc
  apply (Scale.batch_priced w hd hm hr hNs cont).mono (fun _ h => h)
  change b + (q.batchSize:ℝ) * (lg (r.card + 1:ℝ) + w.value s.N) + s.spare ≤ _
  have he : w.value s.N = 1/(q.X:ℝ)^θ := Scale.fractional_start (s := s) ht hs hc
  rw [he]
  apply (add_le_add le_rfl hsp).trans
  exact le_of_eq (by ring)

theorem fine_insert (ht : 0 < θ) (hs : θ ≤ q.θ) (hc : ContinuousRound c θ)
    {r : Finset (Fin n)} {P : Promise n} (hr : Known P r) (hj : j = n-r.card)
    (hx : q.X^12 ≤ j) :
    CanSort P (ent n - ent r.card + (j:ℝ)*(1/(q.X:ℝ)^θ + 2/q.t)) := by
  have hp : 0 < (q.t:ℝ) := Nat.cast_pos.mpr q.tp
  have hx' := Nat.cast_pos (α := ℝ) |>.mpr q.xp
  have h := BatchBound.schedule (m := q.batchSize) (h := q.threshold)
    (e := 1/(q.X:ℝ)^θ+1/q.t) (fine ht hs hc) q.mp (by positivity) hr
  apply h.mono (fun _ h => h)
  have hold : ((q.threshold:ℝ)+q.batchSize) ≤ (j:ℝ)/q.t := by
    rw [le_div_iff₀ hp]
    exact_mod_cast q.overhead.trans hx
  have hlt : ((q.threshold-r.card:ℕ):ℝ) ≤ q.threshold := Nat.cast_le.mpr (Nat.sub_le _ _)
  have hje : (j:ℝ) = (n:ℝ)-r.card := by rw [hj,Nat.cast_sub (card_le_n _)]
  unfold budget
  rw [← hje]
  simp only [div_eq_mul_inv] at hold ⊢
  linarith only [hold,hlt]

end Plan
end
end Sorting
