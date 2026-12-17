module

public import Sorting.Live.Sizing

@[expose] public section

/-!
# The finite mesh and its board
-/

namespace Sorting.Live
open Finset

noncomputable section


open Pooling (Tray)
variable {t : ℕ} {N d : ℝ}

abbrev Levels (t : ℕ) := Fin (t^2+1)

def len (N : ℝ) (i : Levels t) :=
  min N (N/grain t*(2:ℝ)^((i.val:ℝ)/t))

def price (N : ℝ) (i : Levels t) := lg (len N i) + value (N/grain t) (len N i)

namespace Sizing
variable (s : Sizing t N)
include s

theorem cp : 0 < N/grain t := div_pos s.np (Nat.cast_pos.mpr s.ng)

theorem low (i : Levels t) : N/grain t ≤ len N i := by
  apply le_min (div_le_self s.np.le (Nat.one_le_cast.mpr s.ng))
  exact le_mul_of_one_le_right s.cp.le (Real.one_le_rpow (by norm_num) (by positivity))

theorem lp (i : Levels t) : 0 < len N i := s.cp.trans_le (s.low i)

theorem close (i : Levels t) (h : (t:ℝ)*lg (d/(N/grain t)) ≤ i.val)
    (hp : 0 < d) (hd : d ≤ N) : d ≤ len N i := by
  apply le_min hd
  have hu := (le_div_iff₀ s.tp).mpr (show lg (d/(N/grain t))*t ≤ i.val by rwa [mul_comm])
  have hc := s.cp
  apply (Real.logb_le_logb (by norm_num : (1:ℝ) < 2) hp (by positivity)).mp
  rw [show lg (d/(N/grain t)) = lg d-lg (N/grain t) from Real.logb_div hp.ne' hc.ne'] at hu
  change lg d ≤ lg (N/grain t*(2:ℝ)^((i.val:ℝ)/t))
  rw [Tray.log_size hc]
  linarith only [hu]

theorem high : len N (Fin.last (t^2)) = N := by
  refine le_antisymm (min_le_left _ _) (s.close _ ?_ s.np le_rfl)
  rw [show N/(N/grain t) = (grain t:ℝ) by
    have := s.np;have := Nat.cast_pos (α := ℝ) |>.mpr s.ng;field_simp]
  exact s.levels

theorem cover (ha : N/grain t ≤ d) (hb : d ≤ N) :
    ∃ i : Levels t, d ≤ len N i ∧ lg (len N i) ≤ lg d+1/t := by
  have hp := s.cp.trans_le ha
  have he : d/(N/grain t) ≤ grain t := by
    rw [div_le_iff₀ s.cp,mul_div_cancel₀ _ (Nat.cast_pos.mpr s.ng).ne']
    exact hb
  have hg : (t:ℝ)*lg (d/(N/grain t)) ≤ ((t^2:ℕ):ℝ) :=
    (mul_le_mul_of_nonneg_left (lg_mono (div_pos hp s.cp) he) s.tp.le).trans s.levels
  let i : Levels t := ⟨⌈(t:ℝ)*lg (d/(N/grain t))⌉₊,Nat.lt_succ_of_le (Nat.ceil_le.mpr hg)⟩
  refine ⟨i,s.close i (Nat.le_ceil _) hp hb,?_⟩
  apply le_trans (lg_mono (s.lp i) (min_le_right _ _))
  have hl : (i.val:ℝ)/t ≤ lg (d/(N/grain t))+1/t := by
    rw [div_le_iff₀ s.tp,add_mul,div_mul_cancel₀ _ s.tp.ne',mul_comm (lg _)]
    exact (Nat.ceil_lt_add_one (mul_nonneg s.tp.le (lg_nonneg ((one_le_div s.cp).mpr ha)))).le
  rw [Tray.log_size s.cp]
  rw [show lg (d/(N/grain t)) = lg d-lg (N/grain t) from Real.logb_div hp.ne' s.cp.ne'] at hl
  linarith only [hl]

theorem monotone (i j : Levels t) (h : i ≤ j) : len N i ≤ len N j := by
  apply min_le_min le_rfl
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) s.tp.le)) s.cp.le

def board (s : Sizing t N) : Board where
  J := t^2+1
  t := t
  H := groups t
  m := batch t
  N := N
  G := grain t
  σ := density t
  D := len N
  price := price N
  top := Fin.last _
  tp := by exact_mod_cast s.ten
  hp := Nat.pow_pos (Nat.cast_pos.mp s.tp)
  gp := s.ng
  np := s.space
  sp := s.dens
  initial := s.high
  spans := fun i => (div_le_iff₀ (Nat.cast_pos.mpr s.ng)).mp (s.low i)
  one := fun i => (one_le_pow₀ s.one).trans (s.coarse.trans (s.low i))
  fits := fun i => le_add_of_nonneg_right (value_p s.cp (s.lp i)).le
  room := fun i => s.room (s.low i)
  mass := s.mass
  batch := s.batch_le
  penalty := s.penalty

end Sizing

end
end Sorting.Live
