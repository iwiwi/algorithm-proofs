module

public import Coord.Prune
public import Coord.SplitPricePinning

/-!
From a coordinated run to size. The finite-product moment estimates and
red/blue pruning arguments adapt SplitPriceRun and SplitPriceLB from
SortForge (MIT, copyright 2026 totomanov). See THIRD_PARTY.md.
-/

@[expose] public section

namespace Coordinated
open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplitPriceHyper SplitPricePinning
open SplinePotential

/-- The finite seed space. Each coordinate admits the specified guard biases. -/
abbrev Atom := Fin 46700000000000000000000
abbrev World (S : Nat) := Fin S → Atom
abbrev Law (S : Nat) := Fin S → Atom → Rat
abbrev Obs (S : Nat) := World S → Bool

def inc {S : Nat} (f : Obs S) : Prop :=
  ∀ x y : World S, (∀ i, x i ≤ y i) → f x = true → f y = true

def cap (x : Rat) := 128 * x * (1 - x)

/-- One family of runs must satisfy the estimate at every allowed law.
Only the observed output has a monotonicity requirement. The fixed loss
allows cutting the graph at a constant scale and rounding fresh thresholds. -/
def Funded {n : Nat} (net : Net n) : Prop :=
  ∃ (S : Nat) (y x : World S → Fin n → Bool),
    (∀ ω, applyNet net (x ω) = y ω) ∧
    (∀ w, inc (fun ω => y ω w)) ∧
    ∀ {t : Rat}, 0 ≤ t → t ≤ 1 / 10000000000000000000000000000 → ∀ pins : Fin S → Bool,
      (7113 / 5000 : Rat) * (n : Rat) ≤
        expProd (seedLaw t pins) (fun ω => (collisions net (x ω) : Rat)) +
        sumFinRat (fun w => cap (expProd (seedLaw t pins) (fun ω => indBool (y ω w)))) +
        (1 / 50000) * n + 100000000000000 * n * t + 1000000000000000000000000 * (countPins pins : Rat) + 1000000000

theorem expProd_indBool_bounds {M S : Nat} {μ : Fin S → Fin M → Rat}
    (hμ : ∀ i, IsProb (μ i)) (f : (Fin S → Fin M) → Bool) :
    0 ≤ expProd μ (fun ω => indBool (f ω)) ∧ expProd μ (fun ω => indBool (f ω)) ≤ 1 := by
  refine ⟨expProd_nonneg μ (fun i => (hμ i).1) _ (fun ω => by unfold indBool; split <;> decide), ?_⟩
  have h := expProd_mono μ (fun i => (hμ i).1) (fun ω => indBool (f ω)) (fun _ => 1)
    (fun ω => by unfold indBool; split <;> decide)
  rwa [expProd_const μ hμ] at h

theorem cap_nn {x : Rat} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ cap x :=
  rat_mul_nonneg (by grind) (by grind)

private theorem sumFinRat_expProd {M S n : Nat} (μ : Fin S → Fin M → Rat)
    (F : Fin n → (Fin S → Fin M) → Rat) :
    sumFinRat (fun w => expProd μ (F w)) = expProd μ (fun ω => sumFinRat (fun w => F w ω)) := by
  unfold sumFinRat; generalize List.finRange n = l
  induction l with
  | nil => simp [sumListRat, expProd_zero]
  | cons a as ih => simp only [sumListRat, expProd_add, ih]

private theorem two_copy_hamming_wire {M S : Nat} {μ : Fin S → Fin M → Rat} (hμ : ∀ j, IsProb (μ j))
    (b : (Fin S → Fin M) → Bool) :
    let p := expProd μ (fun ω => indBool (b ω))
    2 * p * (1 - p) = expProd μ (fun ω1 => expProd μ (fun ω2 => indBool (b ω1 != b ω2))) := by
  intro p
  have hinner : ∀ ω1, expProd μ (fun ω2 => indBool (b ω1 != b ω2)) =
      (1 - p) * indBool (b ω1) + p * (1 - indBool (b ω1)) := fun ω1 => by
    have hpt : ∀ ω2, indBool (b ω1 != b ω2) =
        indBool (b ω1) * (1 - indBool (b ω2)) + (1 - indBool (b ω1)) * indBool (b ω2) := fun ω2 => by
      cases b ω1 <;> cases b ω2 <;> simp [indBool] <;> grind
    simp only [hpt, expProd_add, expProd_mul_left, expProd_sub, expProd_const _ hμ 1]; dsimp only [p]; grind
  simp only [hinner, expProd_add, expProd_mul_left, expProd_sub, expProd_const _ hμ 1]
  dsimp only [p]; grind

private theorem two_copy_diff_sq {M S : Nat} {μ : Fin S → Fin M → Rat} (hμ : ∀ j, IsProb (μ j))
    (K : (Fin S → Fin M) → Rat) :
    expProd μ (fun ω1 => expProd μ (fun ω2 => (K ω1 - K ω2) * (K ω1 - K ω2))) =
      2 * (expProd μ (fun ω => K ω * K ω) - expProd μ K * expProd μ K) := by
  have hinner : ∀ ω1, expProd μ (fun ω2 => (K ω1 - K ω2) * (K ω1 - K ω2)) =
      K ω1 * K ω1 - 2 * K ω1 * expProd μ K + expProd μ (fun ω2 => K ω2 * K ω2) := fun ω1 => by
    have hpt : ∀ ω2, (K ω1 - K ω2) * (K ω1 - K ω2) = K ω1 * K ω1 + (-(2 * K ω1)) * K ω2 + K ω2 * K ω2 := fun ω2 => by grind
    simp only [hpt, expProd_add, expProd_const _ hμ, expProd_mul_left]; grind
  simp only [hinner, expProd_add, expProd_sub, expProd_const _ hμ]
  have hmid : expProd μ (fun ω1 => 2 * K ω1 * expProd μ K) = 2 * expProd μ K * expProd μ K := by
    rw [show (fun ω1 => 2 * K ω1 * expProd μ K) = (fun ω1 => (2 * expProd μ K) * K ω1) by funext ω1; grind, expProd_mul_left]
  rw [hmid]; grind

/-- Output spline potential bounded by the variance of total ones `K(ω) = countOnes (y ω)`:
    `0 ≤ H` and `H² ≤ 8192 * Var(K)`. -/
theorem cap_sum_sq_le {S n : Nat} {μ : Fin S → Fin 46700000000000000000000 → Rat} (hμ : ∀ j, IsProb (μ j))
    (y : (Fin S → Fin 46700000000000000000000) → (Fin n → Bool)) (hsorted : ∀ ω, IsSorted (y ω)) :
    let H := sumFinRat (fun w => cap (expProd μ (fun ω => indBool (y ω w))))
    let K : (Fin S → Fin 46700000000000000000000) → Rat := fun ω => (countOnes (y ω) : Rat)
    0 ≤ H ∧ H * H ≤ 8192 * (expProd μ (fun ω => K ω * K ω) - expProd μ K * expProd μ K) := by
  intro H K
  let pw : Fin n → Rat := fun w => expProd μ (fun ω => indBool (y ω w))
  have hp01 : ∀ w, 0 ≤ pw w ∧ pw w ≤ 1 := fun w => expProd_indBool_bounds hμ (fun ω => y ω w)
  have hH_nn : 0 ≤ H := sumFinRat_nonneg _ (fun w => cap_nn (hp01 w).1 (hp01 w).2)
  let Sp := sumFinRat (fun w => pw w * (1 - pw w))
  have hH_le : H ≤ 128 * Sp := by
    have hmul : sumFinRat (fun w => 128 * (pw w * (1 - pw w))) = 128 * Sp :=
      sumFinRat_mul_left 128 (fun w => pw w * (1 - pw w))
    rw [← hmul]
    exact sumListRat_mono (fun w => cap (pw w)) (fun w => 128 * (pw w * (1 - pw w))) (List.finRange n)
      (fun w _ => by
        have he := show cap (pw w) ≤ 128 * pw w * (1 - pw w) by unfold cap; grind
        have ha : 128 * pw w * (1 - pw w) = 128 * (pw w * (1 - pw w)) := by grind
        exact ha ▸ he)
  have h2Sp : 2 * Sp = expProd μ (fun ω1 => expProd μ (fun ω2 => sumFinRat (fun w => indBool (y ω1 w != y ω2 w)))) := by
    have hmul : sumFinRat (fun w => 2 * (pw w * (1 - pw w))) = 2 * Sp :=
      sumFinRat_mul_left 2 (fun w => pw w * (1 - pw w))
    rw [← hmul]
    have h1 : sumFinRat (fun w => 2 * (pw w * (1 - pw w))) =
        sumFinRat (fun w => expProd μ (fun ω1 => expProd μ (fun ω2 => indBool (y ω1 w != y ω2 w)))) :=
      sumFinRat_congr _ _ (fun w => by have := two_copy_hamming_wire hμ (fun ω => y ω w); dsimp only [pw]; grind)
    rw [h1, sumFinRat_expProd]
    exact expProd_congr μ _ _ (fun ω1 => sumFinRat_expProd μ (fun w ω2 => indBool (y ω1 w != y ω2 w)))
  let D := fun ω1 ω2 => sumFinRat (fun w => indBool (y ω1 w != y ω2 w))
  have hjen1 : (2 * Sp) * (2 * Sp) ≤ expProd μ (fun ω1 => expProd μ (fun ω2 => D ω1 ω2) * expProd μ (fun ω2 => D ω1 ω2)) := by
    rw [h2Sp]; exact expProd_sq_le μ hμ (fun ω1 => expProd μ (fun ω2 => D ω1 ω2))
  have hjen2 : expProd μ (fun ω1 => expProd μ (fun ω2 => D ω1 ω2) * expProd μ (fun ω2 => D ω1 ω2)) ≤
      expProd μ (fun ω1 => expProd μ (fun ω2 => D ω1 ω2 * D ω1 ω2)) :=
    expProd_mono μ (fun j => (hμ j).1) _ _ (fun ω1 => expProd_sq_le μ hμ (fun ω2 => D ω1 ω2))
  have hham : expProd μ (fun ω1 => expProd μ (fun ω2 => D ω1 ω2 * D ω1 ω2)) =
      expProd μ (fun ω1 => expProd μ (fun ω2 => (K ω1 - K ω2) * (K ω1 - K ω2))) :=
    expProd_congr μ _ _ (fun ω1 => expProd_congr μ _ _ (fun ω2 => sorted_hamming_sq (hsorted ω1) (hsorted ω2)))
  have hvar := two_copy_diff_sq hμ K
  have hSp_nn : 0 ≤ Sp := sumFinRat_nonneg _ (fun w => rat_mul_nonneg (hp01 w).1 (by have := (hp01 w).2; grind))
  have hsq : H * H ≤ (128 * Sp) * (128 * Sp) := by
    have := rat_mul_nonneg (show 0 ≤ 128 * Sp - H by grind) (show 0 ≤ 128 * Sp + H by grind); grind
  refine ⟨hH_nn, ?_⟩; rw [hham, hvar] at hjen2; grind
private theorem exists_pos_of_isProb {M : Nat} {p : Fin M → Rat} (hp : IsProb p) :
    ∃ v : Fin M, 0 < p v := by
  refine Classical.byContradiction fun hall => ?_
  have hle0 : ∀ v : Fin M, p v ≤ 0 := fun v => by
    by_cases h : 0 < p v
    · exact absurd ⟨v, h⟩ hall
    · grind
  have hsum : sumFinRat p ≤ 0 := by
    have h1 := sumFinRat_mono p (fun _ => (0 : Rat)) hle0
    rw [sumFinRat_const] at h1; grind
  have := hp.2; grind

private theorem sumFinRat_strict_lt {M : Nat} {p f : Fin M → Rat} (hp : IsProb p) {c : Rat}
    (hlt : ∀ v : Fin M, f v < c) :
    sumFinRat (fun v => p v * f v) < c := by
  obtain ⟨v0, hv0⟩ := exists_pos_of_isProb hp
  have hdiff : 0 < sumFinRat (fun v => p v * (c - f v)) := by
    rw [sumFinRat_split_one v0]
    have hfirst : 0 < p v0 * (c - f v0) := by
      have hcf : 0 < c - f v0 := by have := hlt v0; grind
      have := Rat.mul_lt_mul_of_pos_left hcf hv0; simpa using this
    have hrest : 0 ≤ sumFinRat (fun v => if v = v0 then (0 : Rat) else p v * (c - f v)) :=
      sumFinRat_nonneg _ (fun v => by
        by_cases h : v = v0
        · simp [h]
        · simp only [h, ↓reduceIte]; exact rat_mul_nonneg (hp.1 v) (by have := hlt v; grind))
    grind
  have hlin : sumFinRat (fun v => p v * (c - f v)) = c - sumFinRat (fun v => p v * f v) := by
    have h1 : sumFinRat (fun v => p v * (c - f v)) = sumFinRat (fun v => p v * c - p v * f v) :=
      sumFinRat_congr _ _ (fun v => by grind)
    rw [h1, sumFinRat_sub, sumFinRat_mul_right, hp.2]; grind
  grind

theorem exists_ge_of_expProd_ge {M S : Nat} {μ : Fin S → Fin M → Rat} (hμ : ∀ j, IsProb (μ j))
    (g : (Fin S → Fin M) → Rat) {c : Rat} (hge : c ≤ expProd μ g) :
    ∃ ω : Fin S → Fin M, c ≤ g ω := by
  induction S with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    simpa [expProd] using hge
  | succ S ih =>
    refine Classical.byContradiction fun hall => ?_
    have hlt_sub : ∀ v : Fin M,
        expProd (tailFin μ) (fun ω' => g (consFin v ω')) < c := fun v =>
      Classical.byContradiction fun hnot => by
        have hge' : c ≤ expProd (tailFin μ) (fun ω' => g (consFin v ω')) := by grind
        obtain ⟨ω', hω'⟩ := ih (fun i => hμ i.succ) (fun ω' => g (consFin v ω')) hge'
        exact hall ⟨consFin v ω', hω'⟩
    have hlt := sumFinRat_strict_lt (hμ ⟨0, Nat.succ_pos _⟩) hlt_sub
    have hdef : expProd μ g = sumFinRat (fun v => μ ⟨0, Nat.succ_pos _⟩ v * expProd (tailFin μ) (fun ω' => g (consFin v ω'))) := rfl
    grind

private theorem rho_mul_pow (k : Nat) : rho ^ k * ((1000000000000 ^ k : Nat) : Rat) = 1 := by
  induction k with
  | zero => simp [Rat.pow_zero]
  | succ k ih =>
    rw [Rat.pow_succ, Nat.pow_succ, Rat.natCast_mul]
    have hr : rho * ((1000000000000 : Nat) : Rat) = 1 := by unfold rho; grind
    have h1 : rho ^ k * rho * (((1000000000000 ^ k : Nat) : Rat) * ((1000000000000 : Nat) : Rat)) =
        (rho ^ k * ((1000000000000 ^ k : Nat) : Rat)) * (rho * ((1000000000000 : Nat) : Rat)) := by grind
    rw [h1, ih, hr]; grind

private theorem inv_rho_pow (k : Nat) : 1 / rho ^ k = ((1000000000000 ^ k : Nat) : Rat) := by
  have hmul := rho_mul_pow k
  have hne : rho ^ k ≠ 0 := fun h => by rw [h] at hmul; grind
  apply rat_mul_right_cancel hne
  rw [Rat.div_mul_cancel hne]; grind

private theorem single_pass_from_runs_body (d B m n0 : Nat)
    (hd_eq : d = 1000000000000000000000000000000000000000000000)
    (hB_eq : B = 1000000000000 ^ (2 * d))
    (hm_eq : m = 93400000000000000000000 * (d * B) * (d * B))
    (hn0_eq : n0 = 1000000000000000000000000000000000 * m)
    {n : Nat} (hn : n0 ≤ n) (net : Net n) (hsort : Sorts n net) (run : Funded net) :
    ∃ x : Fin n → Bool, 569 * n ≤ 400 * collisions net x := by
  obtain ⟨S, y_end, x_of, hreal, hmono, htel⟩ := run
  have hsorted : ∀ ω, IsSorted (y_end ω) := fun ω => hreal ω ▸ hsort (x_of ω)
  have hBpos : 0 < B := by rw [hB_eq]; exact Nat.pow_pos (by decide : 0 < 1000000000000)
  have hd_ge : 1 ≤ d := by omega
  have hm_ge : 1 ≤ m := by
    rw [hm_eq]; have hd0 : 0 < d := by omega
    have h1 : 0 < d * B := Nat.mul_pos hd0 hBpos
    have h2 : 0 < 93400000000000000000000 * (d * B) := Nat.mul_pos (by decide) h1
    exact Nat.mul_pos h2 h1
  have hn_pos : 0 < n := by omega
  have hn_rpos : (0 : Rat) < (n : Rat) := Rat.natCast_lt_natCast.mpr hn_pos
  let f : (Fin S → Fin 46700000000000000000000) → Rat := fun ω => (countOnes (y_end ω) : Rat) / (n : Rat)
  have hf_mono : MonoFin f := fun ω1 ω2 hle => by
    dsimp only [f]
    have hc : (countOnes (y_end ω1) : Rat) ≤ (countOnes (y_end ω2) : Rat) := by
      rw [countOnes_eq_sumFinRat, countOnes_eq_sumFinRat]
      refine sumFinRat_mono _ _ (fun w => ?_)
      cases h1 : y_end ω1 w
      · cases y_end ω2 w <;> simp [indBool]; decide
      · have h2 : y_end ω2 w = true := hmono w ω1 ω2 hle h1
        rw [h2]; simp [indBool]
    have hnn := rat_div_nonneg (show 0 ≤ (countOnes (y_end ω2) : Rat) - (countOnes (y_end ω1) : Rat) by grind) hn_rpos
    rw [Rat.div_def] at hnn; rw [Rat.div_def, Rat.div_def]; grind
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω => rat_div_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le _)) hn_rpos
  have hf1 : ∀ ω, f ω ≤ 1 := fun ω => by
    have hle : (countOnes (y_end ω) : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr (countOnes_le _)
    have hnn := rat_div_nonneg (show 0 ≤ (n : Rat) - (countOnes (y_end ω) : Rat) by grind) hn_rpos
    have hnn1 : ((n : Rat) - (countOnes (y_end ω) : Rat)) / (n : Rat) = 1 - f ω := by
      apply rat_mul_right_cancel (show (n : Rat) ≠ 0 by grind)
      rw [Rat.div_mul_cancel (by grind)]
      have hfc : f ω * (n : Rat) = (countOnes (y_end ω) : Rat) := Rat.div_mul_cancel (by grind)
      grind
    grind
  let ε : Rat := 1 / 10000000000000000000000000000
  have hB_rpos : (0 : Rat) < (B : Rat) := Rat.natCast_lt_natCast.mpr hBpos
  have hd_rpos : (0 : Rat) < (d : Rat) := Rat.natCast_lt_natCast.mpr (Nat.lt_of_lt_of_le (by decide : 0 < 1) hd_ge)
  have hDB_pos : (0 : Rat) < (d : Rat) * (B : Rat) := by
    have := Rat.mul_lt_mul_of_pos_left hB_rpos hd_rpos; simpa using this
  let β : Rat := 1 / ((d : Rat) * (B : Rat))
  have hβ0 : 0 < β := Classical.byContradiction fun hle => by
    have hm := Rat.mul_le_mul_of_nonneg_right (show β ≤ 0 by grind) (show 0 ≤ (d : Rat) * (B : Rat) by grind)
    dsimp only [β] at hm; rw [Rat.div_mul_cancel (by grind), Rat.zero_mul] at hm; grind
  have hβ_eq : 93400000000000000000000 / (m : Rat) ≤ β * β := by
    have hm_r : (m : Rat) = 93400000000000000000000 * ((d : Rat) * (B : Rat)) * ((d : Rat) * (B : Rat)) := by
      rw [hm_eq]; simp only [Rat.natCast_mul]; grind
    have hsq_pos : (0 : Rat) < ((d : Rat) * (B : Rat)) * ((d : Rat) * (B : Rat)) := by
      have := Rat.mul_lt_mul_of_pos_left hDB_pos hDB_pos; simpa using this
    have heq : 93400000000000000000000 / (m : Rat) = β * β := by
      apply rat_mul_right_cancel (show (m : Rat) ≠ 0 by grind)
      rw [Rat.div_mul_cancel (by grind), hm_r]
      have h1 : β * ((d : Rat) * (B : Rat)) = 1 := Rat.div_mul_cancel (by grind)
      have h2 : β * β * (93400000000000000000000 * ((d : Rat) * (B : Rat)) * ((d : Rat) * (B : Rat))) =
          93400000000000000000000 * (β * ((d : Rat) * (B : Rat))) * (β * ((d : Rat) * (B : Rat))) := by grind
      rw [h2, h1]; grind
    grind
  obtain ⟨t, pinned, ht0, htε, hpins_le, hvar_f⟩ :=
    pinning_lemma f hf_mono hf0 hf1 (ε := ε) (by dsimp only [ε]; grind) (by dsimp only [ε]; grind) hd_ge hm_ge hβ0 hβ_eq
  have hprob := seedLaw_isProb ht0 (by dsimp only [ε] at htε; grind) pinned
  have hvar_bd : expProd (seedLaw t pinned) (fun ω => sq (f ω)) - sq (expProd (seedLaw t pinned) f) ≤ 4 / 100000000000000000 := by
    have hterm1 : (1 / rho ^ (2 * d)) * β = 1 / (d : Rat) := by
      rw [inv_rho_pow (2 * d), ← hB_eq]
      dsimp only [β]
      apply rat_mul_right_cancel (show (d : Rat) ≠ 0 by grind)
      rw [Rat.div_mul_cancel (by grind)]
      have h1 : (B : Rat) * (1 / ((d : Rat) * (B : Rat))) * (d : Rat) =
          (1 / ((d : Rat) * (B : Rat))) * ((d : Rat) * (B : Rat)) := by grind
      rw [h1, Rat.div_mul_cancel (by grind)]
    rw [hterm1] at hvar_f
    have hd_val : (d : Rat) = 1000000000000000000000000000000000000000000000 := by rw [hd_eq]; rfl
    rw [hd_val] at hvar_f; dsimp only [ε] at hvar_f; grind
  let H := sumFinRat (fun w => cap (expProd (seedLaw t pinned) (fun ω => indBool (y_end ω w))))
  let K : (Fin S → Fin 46700000000000000000000) → Rat := fun ω => (countOnes (y_end ω) : Rat)
  have hK_eq : ∀ ω, K ω = (n : Rat) * f ω := fun ω => by
    dsimp only [K, f]; rw [Rat.mul_comm, Rat.div_mul_cancel (by grind)]
  have hEK : expProd (seedLaw t pinned) K = (n : Rat) * expProd (seedLaw t pinned) f := by
    rw [expProd_congr _ K (fun ω => (n : Rat) * f ω) hK_eq, expProd_mul_left]
  have hEK2 : expProd (seedLaw t pinned) (fun ω => K ω * K ω) =
      ((n : Rat) * (n : Rat)) * expProd (seedLaw t pinned) (fun ω => sq (f ω)) := by
    have hpt : ∀ ω, K ω * K ω = ((n : Rat) * (n : Rat)) * sq (f ω) := fun ω => by
      rw [hK_eq ω]; unfold sq; grind
    rw [expProd_congr _ _ _ hpt, expProd_mul_left]
  have hH_sq := cap_sum_sq_le hprob y_end hsorted
  have hH_le : H ≤ (1 / 1000000 : Rat) * (n : Rat) := by
    have hvar_K : expProd (seedLaw t pinned) (fun ω => K ω * K ω) - expProd (seedLaw t pinned) K * expProd (seedLaw t pinned) K ≤
        ((n : Rat) * (n : Rat)) * (4 / 100000000000000000) := by
      rw [hEK2, hEK]
      have hn2 : 0 ≤ (n : Rat) * (n : Rat) := rat_mul_nonneg (by grind) (by grind)
      have := rat_mul_nonneg hn2 (show 0 ≤ 4 / 100000000000000000 - (expProd (seedLaw t pinned) (fun ω => sq (f ω)) - sq (expProd (seedLaw t pinned) f)) by grind)
      unfold sq at this ⊢; grind
    have hH2 : H * H ≤ ((1 / 1000000 : Rat) * (n : Rat)) * ((1 / 1000000 : Rat) * (n : Rat)) := by
      have h1 : H * H ≤ 8192 * (((n : Rat) * (n : Rat)) * (4 / 100000000000000000)) := by
        have := hH_sq.2; dsimp only [H, K] at this ⊢; grind
      have hn2 : 0 ≤ (n : Rat) * (n : Rat) := rat_mul_nonneg (by grind) (by grind)
      have h2 := rat_mul_nonneg hn2 (show (0 : Rat) ≤ (1 / 1000000 : Rat) * (1 / 1000000 : Rat) - 8192 * (4 / 100000000000000000) by grind)
      grind
    refine Classical.byContradiction fun hgt => ?_
    have hpos : 0 < H - (1 / 1000000 : Rat) * (n : Rat) := by grind
    have hsum : 0 < H + (1 / 1000000 : Rat) * (n : Rat) := by have := hH_sq.1; grind
    have hprod := Rat.mul_lt_mul_of_pos_left hsum hpos; simp at hprod; grind
  have htel_inst := htel ht0 (by dsimp only [ε] at htε; grind) pinned
  have ht_loss : 100000000000000 * (n : Rat) * t ≤ (2 / 10000000 : Rat) * (n : Rat) := by
    have h1 := rat_mul_nonneg (show (0 : Rat) ≤ (n : Rat) by grind) (show 0 ≤ ε - t by grind)
    dsimp only [ε] at h1; grind
  have hpin_loss : 1000000000000000000000000 * (countPins pinned : Rat) + 1000000000 ≤ (2 / 10000000 : Rat) * (n : Rat) := by
    have hnat : 10000000 * (1000000000000000000000000 * countPins pinned + 1000000000) ≤ 2 * n := by omega
    have hrat := Rat.natCast_le_natCast.mpr hnat
    simp only [Rat.natCast_mul, Rat.natCast_add] at hrat; grind
  have hexp_ge : (569 / 400 : Rat) * (n : Rat) ≤ expProd (seedLaw t pinned) (fun ω => (collisions net (x_of ω) : Rat)) := by
    dsimp only [H] at hH_le; grind
  obtain ⟨ω, hω⟩ := exists_ge_of_expProd_ge hprob (fun ω => (collisions net (x_of ω) : Rat)) hexp_ge
  refine ⟨x_of ω, ?_⟩
  have hrat : ((569 * n : Nat) : Rat) ≤ ((400 * collisions net (x_of ω) : Nat) : Rat) := by
    simp only [Rat.natCast_mul]; grind
  exact Rat.natCast_le_natCast.mp hrat

/-- The analytic and probabilistic implication with an explicit, symbolic threshold. -/
theorem single_pass_from_runs (run : ∀ {n} (net : Net n), Sorts n net → Funded net) :
    ∃ n0 : Nat, ∀ n : Nat, n0 ≤ n → ∀ net : Net n, Sorts n net →
      ∃ x : Fin n → Bool, 569 * n ≤ 400 * collisions net x :=
  let d : Nat := 1000000000000000000000000000000000000000000000
  let B : Nat := 1000000000000 ^ (2 * d)
  let m : Nat := 93400000000000000000000 * (d * B) * (d * B)
  let n0 : Nat := 1000000000000000000000000000000000 * m
  ⟨n0, fun _ hn net hsort => single_pass_from_runs_body d B m n0 rfl rfl rfl rfl hn net hsort (run net hsort)⟩
private theorem succ_le_pow2_sub_one (m : Nat) : m + 1 ≤ 2 ^ (m + 1) - 1 := by
  induction m with
  | zero => decide
  | succ k ih =>
    have hpow : 1 ≤ 2 ^ (k + 1) := Nat.pow_pos (by decide)
    have hnext : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
    omega

private theorem pruning_induction (n0 : Nat)
    (hsp : ∀ n : Nat, n0 ≤ n → ∀ net : Net n, Sorts n net → ∃ x : Fin n → Bool, 569 * n ≤ 400 * collisions net x)
    (m : Nat) :
    ∀ (n : Nat) (net : Net n), Sorts n net →
      569 * m * n ≤ 400 * net.length + 569 * n0 * (2 ^ m - 1) := by
  induction m with
  | zero => intro _ _ _; simp
  | succ m ih =>
    intro n net hsort
    by_cases hsmall : n < n0
    · have hle := succ_le_pow2_sub_one m
      have h1 : (m + 1) * n ≤ (2 ^ (m + 1) - 1) * n0 :=
        Nat.mul_le_mul hle (Nat.le_of_lt hsmall)
      have h2 : 569 * (m + 1) * n ≤ 569 * n0 * (2 ^ (m + 1) - 1) := by
        rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm n0]; exact Nat.mul_le_mul_left 569 h1
      omega
    · have hge : n0 ≤ n := Nat.le_of_not_lt hsmall
      obtain ⟨x, hx⟩ := hsp n hge net hsort
      obtain ⟨net0, net1, hs0, hs1, hlen⟩ := binomial_pruning net hsort x
      have ih0 := ih (n - countOnes x) net0 hs0
      have ih1 := ih (countOnes x) net1 hs1
      have hk_le : countOnes x ≤ n := countOnes_le x
      have hsplit_n : 569 * m * (n - countOnes x) + 569 * m * countOnes x = 569 * m * n := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hk_le]
      have hpow : 1 ≤ 2 ^ m := Nat.pow_pos (by decide)
      have hpow2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; omega
      have herr : 569 * n0 * (2 ^ m - 1) + 569 * n0 * (2 ^ m - 1) ≤ 569 * n0 * (2 ^ (m + 1) - 1) := by
        rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
      have hstep : 569 * (m + 1) * n = 569 * m * n + 569 * n := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
      omega

/-- One uniform linear error term for every width and every admissible bit count. -/
theorem bound_from_runs (run : ∀ {n} (net : Net n), Sorts n net → Funded net) :
    ∃ C : Nat, ∀ n m : Nat, 2 ^ m ≤ n → ∀ net : Net n, Sorts n net →
      569 * m * n ≤ 400 * net.length + C * n := by
  obtain ⟨n0, hsp⟩ := single_pass_from_runs run
  refine ⟨569 * n0, fun n m hmn net hsort => ?_⟩
  have h := pruning_induction n0 hsp m n net hsort
  have hsub : 2 ^ m - 1 ≤ n := Nat.le_trans (Nat.sub_le _ _) hmn
  have herr : 569 * n0 * (2 ^ m - 1) ≤ 569 * n0 * n := Nat.mul_le_mul_left _ hsub
  omega

end Coordinated
