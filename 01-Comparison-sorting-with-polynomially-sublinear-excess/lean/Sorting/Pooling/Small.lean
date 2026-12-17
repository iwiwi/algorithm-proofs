module

public import Sorting.Pooling.Schedule
public import Sorting.Extension

@[expose] public section

/-!
# An asymptotic local theorem suffices for a uniform bound
-/

namespace Sorting.Pooling
open Finset

noncomputable section

def threshold (c : Params) (b : ℝ) (k : ℕ) :=
  10 + c.start + (k+2*c.p+5) + ⌈1/b⌉₊ + ⌈Real.exp (1/b)⌉₊^k

structure Local (c : Params) (k : ℕ) (b : ℝ) : Prop where
  kp : 0 < k
  bp : 0 < b
  b1 : b ≤ 1
  solve : ContinuousRound c (k:ℝ)⁻¹ b

namespace Local
variable {c : Params} {k t j n : ℕ} {b : ℝ} (u : Local c k b) {s : Finset (Fin n)}
  {P : Promise n}

theorem tp (c : Params) (b : ℝ) (k : ℕ) : 10 ≤ threshold c b k := by
  unfold threshold;omega

def policy (u : Local c k b) (ht : threshold c b k ≤ t) : Policy :=
  have hp := Nat.cast_pos (α := ℝ) |>.mpr u.kp
  have he : ⌈Real.exp (1/b)⌉₊^k ≤ t := by unfold threshold at ht;omega
  have hx : (Real.exp (1/b))^k ≤ (t:ℝ) :=
    (pow_le_pow_left₀ (Real.exp_pos _).le (Nat.le_ceil _) _).trans (by exact_mod_cast he)
  { c := c
    θ := (k:ℝ)⁻¹
    b := b
    k := k
    t := t
    tp := (tp c b k).trans ht
    start := by unfold threshold at ht;omega
    size := by unfold threshold at ht;omega
    θp := inv_pos.mpr hp
    θk := (mul_inv_cancel₀ hp.ne').le
    bp := u.bp
    b1 := u.b1
    bt := by
      have ha := (tp c b k).trans ht
      apply (one_div_le (Nat.cast_pos.mpr (by omega : 0 < t)) u.bp).mpr
      exact Nat.ceil_le.mp (by unfold threshold at ht;omega)
    finish := tan_finish u.bp (by
      have h := Real.rpow_le_rpow (pow_nonneg (Real.exp_pos _).le k) hx (inv_pos.mpr hp).le
      rwa [Real.pow_rpow_inv_natCast (Real.exp_pos _).le u.kp.ne'] at h)
    solve := u.solve }

include u

theorem large {m : ℕ} (hm : threshold c b k ≤ m) (hs : Known P s)
    (hj : j = n-s.card) (h : m^degree k c.p ≤ j) :
    CanSort P (ent n - ent s.card + 6*(j:ℝ)^(1-(degree k c.p:ℝ)⁻¹)) := by
  have ht := (tp c b k).trans hm
  have hp := (Nat.pow_pos (show 0 < m by omega)).trans_le h
  have hd : 0 < degree k c.p := by unfold degree;omega
  obtain ⟨ha,hx,hy⟩ := root_bounds hd h
  let q := u.policy (hm.trans ha)
  apply (q.insert hs hj hx).mono (fun _ e => e)
  apply add_le_add le_rfl
  have he : q.raw = 1/q.t := by
    change 1/(q.t:ℝ)^((k:ℝ)*(k:ℝ)⁻¹) = _
    rw [mul_inv_cancel₀ (Nat.cast_pos.mpr u.kp).ne', Real.rpow_one]
  rw [he]
  apply le_trans _ (rate_bound hp (show 1 ≤ root j (degree k c.p) by omega) hy)
  change (j:ℝ)*(1/q.t + 2/q.t) ≤ (j:ℝ)*(2/q.t)+(j:ℝ)/q.t
  exact le_of_eq (by ring)

theorem insert (hs : Known P s) (hj : j = n-s.card) :
    CanSort P (ent n - ent s.card + threshold c b k*(j:ℝ)^(1-(degree k c.p:ℝ)⁻¹)) := by
  rcases le_total j ((threshold c b k)^degree k c.p) with h|h
  · apply (binary hs).mono (fun _ h => h)
    rw [show (n:ℝ)-s.card = j by rw [hj,Nat.cast_sub (card_le_n _)]]
    apply add_le_add le_rfl
    by_cases hj0 : j = 0
    · rw [hj0,Nat.cast_zero]
      positivity
    have hp := Nat.cast_pos (α := ℝ) |>.mpr (Nat.pos_of_ne_zero hj0)
    have hd : 0 < degree k c.p := by unfold degree;omega
    have he := Real.rpow_le_rpow hp.le
      (show (j:ℝ) ≤ (threshold c b k:ℝ)^degree k c.p by exact_mod_cast h)
        (inv_pos.mpr (Nat.cast_pos.mpr hd)).le
    rw [Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) hd.ne'] at he
    rw [Real.rpow_sub hp, Real.rpow_one, ← mul_div_assoc,le_div_iff₀ (by positivity),
      mul_comm]
    exact mul_le_mul_of_nonneg_right he hp.le
  · apply (u.large le_rfl hs hj h).mono (fun _ h => h)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (show (6:ℝ) ≤ threshold c b k by exact_mod_cast (le_trans (by decide : 6 ≤ 10) (tp c b k)))
      (by positivity))

end Local

end
end Sorting.Pooling
