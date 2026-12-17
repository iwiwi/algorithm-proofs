module

public import Sorting.Pooling.Small

@[expose] public section

/-!
# From the small-capital round to the stronger power bound
-/

namespace Sorting.Pooling
noncomputable section

def params : Params where
  rate := 1/10000
  gain := 1
  p := 200
  minLength := 2^50
  rate_pos := by norm_num
  rate_lt := by norm_num
  gain_pos := by norm_num
  length_pos := by norm_num

def Target : Prop := ∃ b : ℝ, Local params 40000 b

end
end Sorting.Pooling

namespace ComparisonSorting
open Sorting Sorting.Pooling
universe u
variable {n : ℕ}

theorem bridge (h : Target) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    ∃ t : Tree n, Sorts.{u} t ∧
      (t.height:ℝ) ≤ Real.logb 2 (n.factorial:ℝ) + C*(n:ℝ)^(1-1/81221 : ℝ) := by
  obtain ⟨b,hb⟩ := h
  refine ⟨threshold params b 40000,?_,fun n => ?_⟩
  · exact Nat.cast_pos.mpr ((show 0 < 10 by decide).trans_le (Local.tp _ _ _))
  have he := hb.insert (known_empty (n := n) (fun _ => True)) (j := n) (by simp)
  rw [Finset.card_empty,ent_zero,sub_zero] at he
  obtain ⟨t,ht,hb'⟩ := he.uniform
  refine ⟨translate t,translate_sorts ht,?_⟩
  rw [height_translate,one_div,show (81221:ℝ) = ↑(degree 40000 params.p)
    by norm_num [degree,params]]
  exact hb'

theorem bridge_insertion (h : Target) : ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}
    (s : Finset (Fin n)) (prior : Fin n → Fin n → Prop),
    ∃ t : Tree n, Completes.{u} t s prior ∧
      (t.height:ℝ) ≤ Real.logb 2 ((n.factorial:ℝ)/s.card.factorial) +
        C*((n-s.card:ℕ):ℝ)^(1-1/81221 : ℝ) := by
  obtain ⟨b,hb⟩ := h
  refine ⟨threshold params b 40000,?_,fun {n} s prior => ?_⟩
  · exact Nat.cast_pos.mpr ((show 0 < 10 by decide).trans_le (Local.tp _ _ _))
  let P : Promise n := fun r => Agrees s prior r
  have hk : Known P s := by
    intro r hr r' hr' i hi j hj
    exact (hr i hi j hj).trans (hr' i hi j hj).symm
  have hn : (0:ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hs : (0:ℝ) < s.card.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have he : ent s.card ≤ ent n := lg_mono hs (Nat.cast_le.mpr (Nat.factorial_le (card_le_n s)))
  obtain ⟨t,hc,ht⟩ := (hb.insert hk rfl).truncate
    (add_nonneg (sub_nonneg.mpr he) (by positivity))
  refine ⟨translate t, ?_, ?_⟩
  · intro α inst x hx ha
    obtain ⟨r,hr⟩ := ranking hx
    have hp : P r := fun i hi j hj => (hr i j).symm.trans (ha i hi j hj)
    intro i j hij
    rw [run_translate _ r hr, ht r hp, hr, r.apply_symm_apply, r.apply_symm_apply]
    exact hij
  · rw [height_translate, Real.logb_div hn.ne' hs.ne',one_div,show (81221:ℝ) = ↑(degree 40000 params.p) by norm_num [degree,params]]
    exact hc

end ComparisonSorting
