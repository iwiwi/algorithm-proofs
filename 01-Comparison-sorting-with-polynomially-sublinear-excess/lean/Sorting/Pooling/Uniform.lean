module

public import Sorting.Pooling.Roots
public import Sorting.ChainSaving

@[expose] public section

/-!
# Transfer a uniform local rate to all sizes
-/

namespace Sorting.Pooling
open Finset

noncomputable section

/-- Conditions for retaining constant one with every known subchain. -/
structure Uniform (c : Params) (k : ℕ) (θ δ : ℝ) : Prop where
  tp : 0 < θ
  dp : 0 < δ
  dl : δ < 1
  start : c.start ≤ 10^100
  size : k+2*c.p+5 ≤ 10^100
  first : ((100*degree k c.p:ℕ):ℝ)*δ ≤ 1/20
  exponent : (k:ℝ)*θ ≤ 1/2
  slack : 2/10^42 ≤ (k:ℝ)*θ-(degree k c.p:ℝ)*δ
  solve : ContinuousRound c θ

namespace Uniform
variable {c : Params} {k n j t : ℕ} {θ δ : ℝ} (u : Uniform c k θ δ)
  {s : Finset (Fin n)} {P : Promise n}

def policy (u : Uniform c k θ δ) (ht : 10^100 ≤ t) : Policy :=
  have hp : 10 ≤ t := le_trans (by decide) ht
  have h₁ : 1 ≤ (t:ℝ) := by exact_mod_cast (show 1 ≤ t by omega)
  { c := c
    θ := θ
    b := 1
    k := k
    t := t
    tp := hp
    start := u.start.trans ht
    size := u.size.trans ht
    θp := u.tp
    θk := le_trans u.exponent (by norm_num)
    bp := zero_lt_one
    b1 := le_rfl
    bt := one_div_le_one_div_of_le zero_lt_one h₁ |>.trans (by norm_num)
    finish := by
      have hr : 1 ≤ (t:ℝ)^θ := Real.one_le_rpow h₁ u.tp.le
      exact (le_min hr le_rfl).trans (tan_min zero_lt_one _)
    solve := u.solve }

include u

theorem large {m : ℕ} (hm : 10^100 ≤ m) (hs : Known P s) (hj : j = n-s.card)
    (h : m^degree k c.p ≤ j) :
    CanSort P (ent n - ent s.card + (j:ℝ)^(1-δ)) := by
  have hp : 0 < j := (Nat.pow_pos (lt_of_lt_of_le (by decide : 0 < (10:ℕ)^100) hm)).trans_le h
  have hd : 0 < degree k c.p := by unfold degree;omega
  obtain ⟨ht,hx,hy⟩ := root_bounds hd h
  let q := u.policy (hm.trans ht)
  apply (q.insert hs hj hx).mono (fun _ e => e)
  exact add_le_add le_rfl (Roots.rate (by exact_mod_cast hm.trans ht) hp hy hd u.dp.le
    u.exponent u.slack)

theorem small (hs : Known P s) (hj : j = n-s.card)
    (h : j ≤ (10^100:ℕ)^degree k c.p) :
    CanSort P (ent n - ent s.card + (j:ℝ)^(1-δ)) := by
  apply (paired hs hj).mono (fun _ hp => hp)
  apply add_le_add le_rfl
  rcases le_or_gt j 1 with he|he
  · rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · simp [Real.zero_rpow (sub_pos.mpr u.dl).ne']
    · simp
  have hpos : 0 < (j:ℝ) := Nat.cast_pos.mpr (by omega)
  have hv : (j:ℝ)^δ ≤ 9/8 := by
    rw [← pow_mul] at h
    apply le_trans (Real.rpow_le_rpow hpos.le
      (show (j:ℝ) ≤ (10:ℝ)^(100*degree k c.p) by exact_mod_cast h) u.dp.le)
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 10)]
    apply le_trans _ TwoInsert.twentieth
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) u.first
  apply le_trans (b := 8*(j:ℝ)/9)
  · have hw : (j:ℝ) ≤ 3*↑(j/2:ℕ) := by exact_mod_cast (show j ≤ 3*(j/2) by omega)
    linarith only [hw]
  rw [Real.rpow_sub hpos,Real.rpow_one,le_div_iff₀ (Real.rpow_pos_of_pos hpos _)]
  linarith only [mul_le_mul_of_nonneg_right hv hpos.le]

theorem insert (hs : Known P s) (hj : j = n-s.card) :
    CanSort P (ent n - ent s.card + (j:ℝ)^(1-δ)) :=
  (le_total j _).elim (u.small hs hj) (u.large le_rfl hs hj)

theorem all (n : ℕ) :
    CanSort (n := n) (fun _ => True) (ent n + (n:ℝ)^(1-δ)) := by
  have ht := u.insert (known_empty (n := n) (fun _ => True)) (j := n) (by simp)
  rw [card_empty,ent_zero,sub_zero] at ht
  exact ht

end Uniform

end
end Sorting.Pooling
