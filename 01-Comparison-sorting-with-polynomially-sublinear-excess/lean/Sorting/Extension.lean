module

public import Sorting.Optimal

@[expose] public section

/-!
# Extending any given chain

The bound depends on the number of new items. The initial chain may
be arbitrarily long compared with that number. A tree of bounded
height is exhibited even when only its promised inputs matter.
-/

namespace Sorting
noncomputable section
variable {n : ℕ} {P : Promise n}

theorem CanSort.truncate {b : ℝ} (h : CanSort P b) (hb : 0 ≤ b) :
    ∃ t : SortTree n, (t.height:ℝ) ≤ b ∧ ∀ r, P r → t.run (answer r) = r := by
  obtain ⟨t,ht⟩ := h
  let d : Rank n := Equiv.refl _
  refine ⟨t.cut d ⌊b⌋₊, (Nat.cast_le.mpr (Tree.height_cut d _ t)).trans (Nat.floor_le hb), ?_⟩
  intro r hr
  rw [Tree.run_cut _ _ _ _ (Nat.le_floor (ht r hr).2), (ht r hr).1]

end
end Sorting

namespace ComparisonSorting
universe u
open Sorting
variable {n : ℕ}

/-- The supplied relation is the known order on a subset of the labels. -/
def Agrees {α : Type u} [LinearOrder α] (s : Finset (Fin n))
    (prior : Fin n → Fin n → Prop) (x : Fin n → α) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, (x i < x j ↔ prior i j)

def Completes (t : Tree n) (s : Finset (Fin n)) (prior : Fin n → Fin n → Prop) : Prop :=
  ∀ {α : Type u} [LinearOrder α] (x : Fin n → α), Function.Injective x →
    Agrees s prior x → StrictMono (fun k => x (t.run x k))


theorem insertion_one (s : Finset (Fin n)) (prior : Fin n → Fin n → Prop) :
    ∃ t : Tree n, Completes.{u} t s prior ∧
      (t.height:ℝ) ≤ Real.logb 2 ((n.factorial:ℝ)/s.card.factorial) +
        ((n-s.card:ℕ):ℝ)^(1-1/10^36 : ℝ) := by
  let P : Promise n := fun r => Agrees s prior r
  have hk : Known P s := by
    intro r hr r' hr' i hi j hj
    exact (hr i hi j hj).trans (hr' i hi j hj).symm
  have hn : (0:ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hs : (0:ℝ) < s.card.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have he : ent s.card ≤ ent n := lg_mono hs (Nat.cast_le.mpr (Nat.factorial_le (card_le_n s)))
  obtain ⟨t,hc,ht⟩ := (extend_one hk rfl).truncate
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
