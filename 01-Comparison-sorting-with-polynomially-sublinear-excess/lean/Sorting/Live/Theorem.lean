module

public import Sorting.Live.Bound
public import Sorting.Pooling.Theorem
public import Sorting.Solver

@[expose] public section

/-!
# Sorting trees, insertion, and worst-case comparison codes
-/

namespace ComparisonSorting
open Sorting
universe u
variable {n : ℕ}

/-- Height measured over every branch of the tree. -/
theorem live_bound (n : ℕ) :
    ∃ t : Tree n, Sorts.{u} t ∧
      (t.height : ℝ) ≤ Real.logb 2 (n.factorial:ℝ) +
        Live.constant*(n:ℝ)^(1-1/40022 : ℝ) := by
  obtain ⟨t,ht,hb⟩ := (Live.sort n).uniform
  exact ⟨translate t,translate_sorts ht,by rw [height_translate];exact hb⟩

theorem live_insertion (s : Finset (Fin n)) (prior : Fin n → Fin n → Prop) :
    ∃ t : Tree n, Completes.{u} t s prior ∧
      (t.height:ℝ) ≤ Real.logb 2 ((n.factorial:ℝ)/s.card.factorial) +
        Live.constant*((n-s.card:ℕ):ℝ)^(1-1/40022 : ℝ) := by
  let P : Promise n := fun r => Agrees s prior r
  have hk : Known P s := by
    intro r hr r' hr' i hi j hj
    exact (hr i hi j hj).trans (hr' i hi j hj).symm
  have hn : (0:ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hs : (0:ℝ) < s.card.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have he : ent s.card ≤ ent n := lg_mono hs (Nat.cast_le.mpr (Nat.factorial_le (card_le_n s)))
  obtain ⟨t,hc,ht⟩ := (Live.bound hk rfl).truncate
    (add_nonneg (sub_nonneg.mpr he) (mul_nonneg Live.constant_pos.le (by positivity)))
  refine ⟨translate t, ?_, ?_⟩
  · intro α inst x hx ha
    obtain ⟨r,hr⟩ := ranking hx
    have hp : P r := fun i hi j hj => (hr i j).symm.trans (ha i hi j hj)
    intro i j hij
    rw [run_translate _ r hr, ht r hp, hr, r.apply_symm_apply, r.apply_symm_apply]
    exact hij
  · rw [height_translate, Real.logb_div hn.ne' hs.ne']
    exact hc

theorem live_solution :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∃ t : Tree n, Sorts.{u} t ∧
      (t.height:ℝ) ≤ Real.logb 2 (n.factorial:ℝ) +
        C*(n:ℝ)^(1-1/40022 : ℝ) :=
  ⟨Live.constant,Live.constant_pos,live_bound⟩

theorem live_extension :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (s : Finset (Fin n)) (prior : Fin n → Fin n → Prop),
      ∃ t : Tree n, Completes.{u} t s prior ∧
        (t.height:ℝ) ≤ Real.logb 2 ((n.factorial:ℝ)/s.card.factorial) +
          C*((n-s.card:ℕ):ℝ)^(1-1/40022 : ℝ) :=
  ⟨Live.constant,Live.constant_pos,fun {_} => live_insertion⟩

end ComparisonSorting


namespace ExactSorting
open Sorting
universe u

theorem live_bound (n : ℕ) :
    ComparisonSorting.Sorts.{u} (solver n) ∧
    ((solver n).height:ℝ) ≤ Real.logb 2 (n.factorial:ℝ) + Live.constant*(n:ℝ)^(1-1/40022 : ℝ) := by
  obtain ⟨t,ht,hb⟩ := (Live.sort n).uniform
  refine ⟨(optimal.{u} n).1,?_⟩
  rw [(optimal.{u} n).2]
  exact (Nat.cast_le.mpr (S_le ht)).trans hb

set_option exponentiation.threshold 90000 in
theorem live_code {C : ℕ} (hc : (C:ℝ) = Live.constant)
    (n m : ℕ) (h : ((List.range n).map (fun i => i+1)).prod ≤ 2^m) :
    ((build n).height - m)^40022 ≤ C^40022*n^40021 := by
  rw [(build_spec n).2]
  rw [FiniteSorting.factorial] at h
  have he := Nat.sub_le_sub_left (show info n ≤ m from Nat.clog_le_of_le_pow h) (S n)
  apply (Nat.pow_le_pow_left he 40022).trans
  apply Pooling.scaled_power (R := 40022) (by decide)
  rw [Nat.cast_ofNat,hc]
  exact Live.excess n

end ExactSorting

attribute [local instance 2200] instPowNat One.ofOfNat1

set_option exponentiation.threshold 90000 in
theorem FiniteSorting.live_solution :
    ∃ C : Nat, 0 < C ∧ ∀ n : Nat, ∃ h : Nat, ∃ code : (Fin n → Fin n) → Fin h → Bool,
      (∀ r s, Function.Injective r → Function.Injective s → code r = code s → r = s) ∧
      (∀ k : Fin h, ∀ p : Fin h → Bool, ∃ a b : Fin n, a ≠ b ∧
        ∀ r, (∀ j : Fin h, j < k → code r j = p j) →
          (code r k = true ↔ r a < r b)) ∧
      (∀ m : Nat, ((List.range n).map (fun i => i + 1)).prod ≤ 2^m →
        (h - m)^(40022:Nat) ≤ C^(40022:Nat)*n^(40021:Nat)) := by
  obtain ⟨C,hc⟩ := Sorting.Live.natural
  exact ⟨C,Nat.cast_pos (α := ℝ) |>.mp (hc.symm ▸ Sorting.Live.constant_pos),
    fun n => ⟨_,ExactSorting.bits n,(ExactSorting.optimal_bits n).1.1,
      (ExactSorting.optimal_bits n).1.2,ExactSorting.live_code hc n⟩⟩
