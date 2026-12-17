module

public import Sorting.Scale

@[expose] public section

/-!
# Length-dependent upper bounds for future costs

The available local comparison algorithm may depend on the length of the
current cell. Its power bound only has to support the allowance on smaller
intervals. This permits two different slopes with a common crossover.
-/

namespace Sorting.Scale
noncomputable section

variable {c : Params} {s : Scale c} {L : ℝ}

structure Step (s : Scale c) (F : ℝ → ℝ) (L : ℝ) (d : Params) (θ : ℝ) : Prop where
  ample : 1/(d.rate*F L)^d.p ≤ (s.X:ℝ)
  reserve : 1/(s.X:ℝ) ≤ d.rate*F L
  decrease : 2*s.unit ≤ d.gain * (d.rate*F L)
  supports : ∀ z, 0 < z → F z ≤ F L * (L/z)^θ

structure Allowance (s : Scale c) where
  value : ℝ → ℝ
  pos : ∀ {L}, 0 < L → 0 < value L
  anti : ∀ {L D}, 0 < L → L ≤ D → value D ≤ value L
  finish : ∀ {L}, 0 < L → L ≤ s.cut → 1 ≤ value L
  localRound : ∀ L, s.cut ≤ L → L ≤ s.N →
    ∃ (d : Params) (θ cap : ℝ), ContinuousRound d θ cap ∧ d.minLength ≤ L ∧
      value L ≤ 1 ∧ value L ≤ cap ∧ Step s value L d θ

def ordinary (s : Scale c) (hc : ContinuousRound c s.θ) : Allowance s where
  value := s.B
  pos := s.Bp
  anti := s.B_anti
  finish := fun h hl => B_ge h hl
  localRound := by
    intro L hl hn
    have hp := s.cp.trans_le hl
    exact ⟨c,s.θ,1,hc,s.w_min.trans (s.wc.trans hl),B_le hl,B_le hl,
      enough hp hn,b_min_X hp hn,progress hp hn,fun z hz => (s.B_mul hp hz).symm.le⟩

namespace Step

variable {F : ℝ → ℝ} {d : Params} {θ : ℝ} (u : Step s F L d θ)
include u

theorem output {z : Ticket} (hl : s.cut ≤ L)
    (hz : z.Valid L (d.rate*F L) d.p) : (s.X:ℝ)*s.w ≤ z.len := by
  have hp := lt_of_lt_of_le (one_div_pos.mpr s.Xp) u.reserve
  have e := (div_le_iff₀ (pow_pos hp d.p)).mp u.ample
  apply le_trans _ hz.2.2.1
  calc
    _ ≤ ((s.X:ℝ)*s.w)*((s.X:ℝ)*(d.rate*F L)^d.p) := le_mul_of_one_le_right
      (mul_nonneg s.Xp.le s.wp.le) e
    _ = s.cut * (d.rate*F L)^d.p := by unfold cut;ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hl (pow_nonneg hp.le _)

theorem marked {z : Ticket} {k : ℕ} (hl : s.cut ≤ L)
    (hz : z.Valid L (d.rate*F L) d.p) (hk : z.mark = some k) :
    z.len + s.m + 1 ≤ (2:ℝ)^k := by
  have hp := lt_of_lt_of_le (one_div_pos.mpr s.Xp) u.reserve
  have hd := u.output hl hz
  have he := hz.2.2.2 k hk
  have hpow : (0:ℝ) < 2^k := by positivity
  have hlow : (s.X:ℝ)*s.w ≤ (2:ℝ)^k := by nlinarith
  have hw : s.w ≤ (d.rate*F L) * (2:ℝ)^k := by
    apply le_trans _ (mul_le_mul_of_nonneg_right u.reserve hpow.le)
    rw [one_div,← div_eq_inv_mul,le_div_iff₀ s.Xp,mul_comm]
    exact hlow
  linarith [s.w_big]

end Step

end
end Sorting.Scale
