module

public import Sorting.Schedule

@[expose] public section

/-!
# Polynomial saving from one uniform continuous round

The theorem is conditional on the continuous construction. The exponent,
multiplicative constant and sufficient threshold are specified here.
-/

namespace Sorting
open Finset
noncomputable section

variable {c : Params} {θ η : ℝ} {a k n j t : ℕ}

theorem ContinuousRound.smaller {cap : ℝ} (hc : ContinuousRound c θ cap) (he : η ≤ θ) :
    ContinuousRound c η cap := by
  intro I inst L B hL hB hB' hh hn
  obtain ⟨t,ht⟩ := hc I L B hL hB hB' hh hn
  refine ⟨t,fun f hi hf hg => ?_⟩
  obtain ⟨⟨hv,hd⟩,hw⟩ := ht f hi hf hg
  refine ⟨⟨hv,le_trans (add_le_add_right ?_ _) hd⟩,hw⟩
  apply sum_le_sum
  intro i _
  let z := t.run (realAnswer f) i
  change z.charge L B η ≤ z.charge L B θ
  cases hk : z.mark with
  | some k => simp only [Ticket.charge,hk,le_refl]
  | none =>
    have hz : z.Valid L (c.rate * B) c.p := hv i
    have hp := c.length_pos.trans_le hL
    have hd : 0 < z.len := (mul_pos hp (pow_pos (mul_pos c.rate_pos hB) c.p)).trans_le hz.2.2.1
    have h : 1 ≤ L/z.len := (le_div_iff₀ hd).mpr (by linarith [hz.1,hz.2.1])
    simp only [Ticket.charge,hk]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h he)
      hB.le) _

def Params.start (c : Params) : ℕ :=
  max 2 (max ⌈1/c.rate⌉₊ (max ⌈1/c.gain⌉₊ ⌈c.minLength⌉₊))

def Params.exponentDenom (c : Params) (θ : ℝ) : ℕ :=
  max 6 (max (2*c.p) ⌈θ⁻¹⌉₊)

theorem exponent_data (c : Params) (hp : 0 < θ) :
    6 ≤ c.exponentDenom θ ∧ 2*c.p ≤ c.exponentDenom θ ∧
    ((c.exponentDenom θ:ℕ):ℝ)⁻¹ ≤ θ := by
  have ha : 6 ≤ c.exponentDenom θ := le_max_left _ _
  have hb : 2*c.p ≤ c.exponentDenom θ := le_max_of_le_right (le_max_left _ _)
  have hd : ⌈θ⁻¹⌉₊ ≤ c.exponentDenom θ := le_max_of_le_right (le_max_right _ _)
  refine ⟨ha,hb,(inv_le_comm₀ ?_ hp).mpr ((Nat.le_ceil _).trans (Nat.cast_le.mpr hd))⟩
  exact Nat.cast_pos.mpr (by omega)

theorem start_two (c : Params) : 2 ≤ c.start := le_max_left _ _

def Params.plan (c : Params) (ha : 6 ≤ a) (hb : 2*c.p ≤ a) (ht : c.start ≤ t) :
    Plan c :=
  have h : 2 ≤ t := (start_two c).trans ht
  have hp : 0 < (t:ℝ) := Nat.cast_pos.mpr (by omega)
  have hr : ⌈1/c.rate⌉₊ ≤ t := (le_max_of_le_right (le_max_left _ _)).trans ht
  have hg : ⌈1/c.gain⌉₊ ≤ t :=
    (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))).trans ht
  have hl : ⌈c.minLength⌉₊ ≤ t :=
    (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))).trans ht
  { a := a
    t := t
    X := t^a
    a_big := hb
    a_six := ha
    t_big := h
    X_eq := rfl
    X_big := by
      have h8 : 8 ≤ t^3 := Nat.pow_le_pow_left h 3
      apply (Nat.mul_le_mul_right (t^3) h8).trans
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by omega) ha
    rate := (one_div_le hp c.rate_pos).mpr (Nat.ceil_le.mp hr)
    gain := (one_div_le hp c.gain_pos).mpr (Nat.ceil_le.mp hg)
    min := Nat.ceil_le.mp hl }

def root (j k : ℕ) : ℕ := ⌊(j:ℝ)^((k:ℝ)⁻¹)⌋₊

theorem root_bounds (hk : 0 < k) (h : t^k ≤ j) :
    t ≤ root j k ∧ (root j k)^k ≤ j ∧ (j:ℝ)^(k:ℝ)⁻¹ ≤ (root j k:ℝ) + 1 := by
  have hnn : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
  have hm := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ (t:ℝ)^k)
    (show (t:ℝ)^k ≤ j by exact_mod_cast h)
    (show 0 ≤ (k:ℝ)⁻¹ by positivity)
  rw [Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) hk.ne'] at hm
  refine ⟨Nat.le_floor hm,?_,(Nat.lt_floor_add_one _).le⟩
  have he := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) (root j k))
    (Nat.floor_le (Real.rpow_nonneg hnn ((k:ℝ)⁻¹))) k
  rw [Real.rpow_inv_natCast_pow hnn hk.ne'] at he
  exact_mod_cast he

theorem rate_bound {j k t : ℕ} (hj : 0 < j) (ht : 1 ≤ t)
    (hr : (j:ℝ)^(k:ℝ)⁻¹ ≤ (t:ℝ)+1) :
    (j:ℝ)*(2/(t:ℝ)) + (j:ℝ)/t ≤ 6 * (j:ℝ) ^ (1-(k:ℝ)⁻¹) := by
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  have ht' : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have ht'' : 0 < (t:ℝ) := by linarith
  have hr' : 0 < (j:ℝ)^(k:ℝ)⁻¹ := by positivity
  rw [Real.rpow_sub hj',Real.rpow_one, ← mul_div_assoc,← add_div,← mul_div_assoc,
    div_le_div_iff₀ ht'' hr']
  nlinarith [mul_le_mul_of_nonneg_left (show (j:ℝ)^(k:ℝ)⁻¹ ≤ 2*t by linarith) hj'.le]

theorem Plan.insert_bound {q : Plan c} (hc : ContinuousRound c q.θ)
    {r : Finset (Fin n)} {P : Promise n} (hr : Known P r) (hj : j = n-r.card)
    (hx : q.X^12 ≤ j) :
    CanSort P (ent n - ent r.card + ((j:ℝ)*(2/q.t) + (j:ℝ)/q.t)) := by
  have ht : 0 < (q.t:ℝ) := Nat.cast_pos.mpr q.tp
  have h := BatchBound.schedule (m := q.batchSize) (h := q.threshold) (e := 2/q.t) (@Plan.bound c q hc) q.mp (by positivity) hr
  apply h.mono (fun _ h => h)
  have hold : ((q.threshold:ℝ)+q.batchSize) ≤ (j:ℝ)/q.t := by
    rw [le_div_iff₀ ht]
    exact_mod_cast q.overhead.trans hx
  have hlt : ((q.threshold-r.card:ℕ):ℝ) ≤ q.threshold := Nat.cast_le.mpr (Nat.sub_le _ _)
  have hje : (j:ℝ) = (n:ℝ)-r.card := by rw [hj, Nat.cast_sub (card_le_n _)]
  unfold budget
  rw [← hje]
  linarith

/-- Conditional insertion theorem with a constant independent of the
length of the already sorted chain. -/
theorem insert_power (hc : ContinuousRound c (a:ℝ)⁻¹) (ha : 6 ≤ a) (hb : 2*c.p ≤ a)
    {r : Finset (Fin n)} {P : Promise n} (hr : Known P r) (hj : j = n-r.card)
    (h : c.start^(a*12) ≤ j) :
    CanSort P (ent n - ent r.card + 6*(j:ℝ)^(1-((a*12:ℕ):ℝ)⁻¹)) := by
  have hk : 0 < a*12 := by omega
  obtain ⟨ht,hx,hy⟩ := root_bounds hk h
  let q := c.plan ha hb ht
  have he : q.X^12 ≤ j := by
    rw [pow_mul] at hx
    exact hx
  have hp : 0 < j := (Nat.pow_pos (show 0 < c.start by have := start_two c;omega)).trans_le h
  have ht' : 1 ≤ root j (a*12) := by have := start_two c;omega
  apply (Plan.insert_bound (q := q) hc hr hj he).mono (fun _ h => h)
  exact add_le_add_right (rate_bound hp ht' hy) _

theorem D_explicit (hc : ContinuousRound c (a:ℝ)⁻¹) (ha : 6 ≤ a) (hb : 2*c.p ≤ a)
    (h : c.start^(a*12) ≤ n) :
    (D n:ℝ) ≤ 6*(n:ℝ)^(1-((a*12:ℕ):ℝ)⁻¹) := by
  apply excess_le
  have h' := insert_power hc ha hb (known_empty (n := n) (fun _ => True)) (by simp) h
  simpa using h'

/-- The exact asymptotic question. -/
def PowerSaving : Prop :=
  ∃ ε C : ℝ, ∃ n₀ : ℕ, 0 < ε ∧ ε < 1 ∧ 0 < C ∧
    ∀ n : ℕ, n₀ ≤ n → (D n:ℝ) ≤ C * (n:ℝ)^(1-ε)

theorem reduction (hc : ContinuousRound c θ) (hp : 0 < θ) : PowerSaving := by
  let a := c.exponentDenom θ
  obtain ⟨ha,hb,he⟩ := exponent_data c hp
  have hg : 1 < ((a*12:ℕ):ℝ) := by
    exact_mod_cast (show 1 < a*12 by unfold a;omega)
  refine ⟨((a*12:ℕ):ℝ)⁻¹,6,c.start^(a*12),inv_pos.mpr (zero_lt_one.trans hg),
    inv_lt_one_of_one_lt₀ hg, by norm_num,fun _ h => D_explicit (hc.smaller he) ha hb h⟩

end
end Sorting
