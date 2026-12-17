module

public import Sorting.Pooling.Uniform
public import Sorting.Extension

@[expose] public section

/-!
# An all-size improvement from changing only the outer reduction
-/

namespace Sorting.Pooling
noncomputable section

def denominator : ℕ := 133333333333333333333433333333333333
def power : ℝ := 1/133333333333333333333433333333333333

theorem steady : Uniform Steady.params (3*10^31) Flex.theta power := by
  refine ⟨Flex.tp,by norm_num [power],by norm_num [power],
    Fixed.start_small,by decide,?_,?_,?_,Steady.round⟩
  all_goals norm_num [show Steady.params.p = 2*10^8 by rfl,degree,Flex.theta,power]

theorem excess (n : ℕ) : (D n:ℝ) ≤ (n:ℝ)^(1-power) := excess_le (steady.all n)

end
end Sorting.Pooling

namespace ComparisonSorting
open Sorting
universe u
variable {n : ℕ}

/-- Height measured over every branch of the tree. -/
theorem mesh_bound (n : ℕ) :
    ∃ t : Tree n, Sorts.{u} t ∧
      (t.height : ℝ) ≤ Real.logb 2 (n.factorial:ℝ) +
        (n:ℝ)^(1-1/133333333333333333333433333333333333 : ℝ) := by
  obtain ⟨t,ht,hb⟩ := (Pooling.steady.all n).uniform
  exact ⟨translate t,translate_sorts ht,by rw [height_translate];exact hb⟩

theorem mesh_insertion (s : Finset (Fin n)) (prior : Fin n → Fin n → Prop) :
    ∃ t : Tree n, Completes.{u} t s prior ∧
      (t.height:ℝ) ≤ Real.logb 2 ((n.factorial:ℝ)/s.card.factorial) +
        ((n-s.card:ℕ):ℝ)^(1-1/133333333333333333333433333333333333 : ℝ) := by
  let P : Promise n := fun r => Agrees s prior r
  have hk : Known P s := by
    intro r hr r' hr' i hi j hj
    exact (hr i hi j hj).trans (hr' i hi j hj).symm
  have hn : (0:ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hs : (0:ℝ) < s.card.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have he : ent s.card ≤ ent n := lg_mono hs (Nat.cast_le.mpr (Nat.factorial_le (card_le_n s)))
  obtain ⟨t,hc,ht⟩ := (Pooling.steady.insert hk rfl).truncate
    (add_nonneg (sub_nonneg.mpr he) (by positivity))
  refine ⟨translate t, ?_, ?_⟩
  · intro α inst x hx ha
    obtain ⟨r,hr⟩ := ranking hx
    have hp : P r := fun i hi j hj => (hr i j).symm.trans (ha i hi j hj)
    intro i j hij
    rw [run_translate _ r hr, ht r hp, hr, r.apply_symm_apply, r.apply_symm_apply]
    exact hij
  · rw [height_translate, Real.logb_div hn.ne' hs.ne']
    exact hc

end ComparisonSorting
