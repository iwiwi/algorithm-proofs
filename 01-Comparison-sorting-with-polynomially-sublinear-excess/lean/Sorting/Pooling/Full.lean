module

public import Sorting.Pooling.Budget

@[expose] public section

/-!
# The local construction and the improved worst-case bound
-/

namespace Sorting.Pooling
open Finset

noncomputable section


theorem produce : Producer cutoff := by
  apply producer_of_constructible
  intro L B T M a hb hm
  obtain ⟨x,m,t⟩ := growth a.bp hb hm
  exact t.plan a

theorem funded : Local params 40000 cutoff := by
  refine ⟨by decide,cutoff_pos,cutoff_small.trans (by norm_num),?_⟩
  simpa only [theta,show ((40000:ℕ):ℝ) = 40000 by norm_num] using produce.round cutoff_small

theorem achieved : Target := ⟨cutoff,funded⟩

def constant : ℕ := threshold params cutoff 40000

theorem constant_pos : 0 < constant :=
  (show 0 < 10 by decide).trans_le (Local.tp _ _ _)

end
end Sorting.Pooling

namespace ComparisonSorting
open Sorting Sorting.Pooling
universe u
variable {n : ℕ}

theorem power_bound (n : ℕ) :
    ∃ t : Tree n, Sorts.{u} t ∧
      (t.height:ℝ) ≤ Real.logb 2 (n.factorial:ℝ) +
        constant*(n:ℝ)^(1-1/81221 : ℝ) := by
  have he := funded.insert (known_empty (n := n) (fun _ => True)) (j := n) (by simp)
  rw [Finset.card_empty,ent_zero,sub_zero] at he
  obtain ⟨t,ht,hb⟩ := he.uniform
  refine ⟨translate t,translate_sorts ht,?_⟩
  rw [height_translate,one_div,show (81221:ℝ) = ↑(degree 40000 params.p)
    by norm_num [degree,params]]
  exact hb

theorem power_insertion (s : Finset (Fin n)) (prior : Fin n → Fin n → Prop) :
    ∃ t : Tree n, Completes.{u} t s prior ∧
      (t.height:ℝ) ≤ Real.logb 2 ((n.factorial:ℝ)/s.card.factorial) +
        constant*((n-s.card:ℕ):ℝ)^(1-1/81221 : ℝ) := by
  let P : Promise n := fun r => Agrees s prior r
  have hk : Known P s := by
    intro r hr r' hr' i hi j hj
    exact (hr i hi j hj).trans (hr' i hi j hj).symm
  have hn : (0:ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hs : (0:ℝ) < s.card.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have he : ent s.card ≤ ent n := lg_mono hs (Nat.cast_le.mpr (Nat.factorial_le (card_le_n s)))
  obtain ⟨t,hc,ht⟩ := (funded.insert hk rfl).truncate
    (add_nonneg (sub_nonneg.mpr he) (by positivity))
  refine ⟨translate t, ?_, ?_⟩
  · intro α inst x hx ha
    obtain ⟨r,hr⟩ := ranking hx
    have hp : P r := fun i hi j hj => (hr i j).symm.trans (ha i hi j hj)
    intro i j hij
    rw [run_translate _ r hr, ht r hp, hr, r.apply_symm_apply, r.apply_symm_apply]
    exact hij
  · rw [height_translate, Real.logb_div hn.ne' hs.ne',one_div,
      show (81221:ℝ) = ↑(degree 40000 params.p) by norm_num [degree,params]]
    exact hc

end ComparisonSorting

