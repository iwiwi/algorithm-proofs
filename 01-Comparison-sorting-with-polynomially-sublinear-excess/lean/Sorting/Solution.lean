module

public import Sorting.Problem
public import Sorting.Uniform

@[expose] public section

/-!
# Solution in the standalone model

The same tree works for every choice of ordered value type. The proof uses
ranks to analyze that tree. The program itself only compares two labels.
-/

namespace ComparisonSorting
open Finset
universe u
variable {n : ℕ} {α : Type u} [LinearOrder α] {x : Fin n → α}

theorem ranking (h : Function.Injective x) :
    ∃ r : Sorting.Rank n, ∀ i j, x i < x j ↔ r i < r j := by
  let pred (i) := univ.filter (fun j => x j < x i)
  have lt (i) : (pred i).card < n := by
    have hsub : pred i ⊂ univ := by
      refine ssubset_def.mpr ⟨subset_univ _,fun he => ?_⟩
      exact lt_irrefl _ (mem_filter.mp (he (mem_univ i))).2
    simpa using card_lt_card hsub
  let f := fun i => (⟨(pred i).card,lt i⟩ : Fin n)
  have mono (i j) (hij : x i < x j) : f i < f j := by
    apply Fin.mk_lt_mk.mpr
    apply card_lt_card
    refine ssubset_def.mpr ⟨?_,?_⟩
    · exact fun k hk => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hk).2.trans hij⟩
    · intro he
      exact lt_irrefl _ (mem_filter.mp (he (mem_filter.mpr ⟨mem_univ i,hij⟩))).2
  have inj : Function.Injective f := by
    intro i j he
    by_contra hn
    rcases lt_or_gt_of_ne (h.ne hn) with hh|hh
    · exact (mono _ _ hh).ne he
    · exact (mono _ _ hh).ne he.symm
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),fun i j => ⟨mono i j,?_⟩⟩
  intro hij
  by_contra hx
  rcases (le_of_not_gt hx).eq_or_lt with he|he
  · exact hij.ne (congrArg f (h he).symm)
  · exact (not_lt_of_ge (mono j i he).le) hij

def translate : Sorting.SortTree n → Tree n
  | .leaf r => .leaf r.symm
  | .ask q yes no => .compare q.left q.right q.different (translate yes) (translate no)

theorem height_translate (t : Sorting.SortTree n) : (translate t).height = t.height := by
  induction t with
  | leaf => rfl
  | ask _ _ _ hl hr => simp only [translate,Tree.height,Sorting.Tree.height,hl,hr]

theorem run_translate (t : Sorting.SortTree n) (r : Sorting.Rank n)
    (he : ∀ i j, x i < x j ↔ r i < r j) :
    (translate t).run x = (t.run (Sorting.answer r)).symm := by
  induction t with
  | leaf => rfl
  | ask q _ _ hl hr =>
    simp only [translate,Tree.run,Sorting.Tree.run,Sorting.answer,decide_eq_true_eq,he]
    split
    · exact hl
    · exact hr

theorem translate_sorts {t : Sorting.SortTree n} (ht : Sorting.Correct t) :
    Sorts.{u} (translate t) := by
  intro α inst x hx
  obtain ⟨r,hr⟩ := ranking hx
  intro i j hij
  rw [run_translate _ r hr,ht r,hr,r.apply_symm_apply,r.apply_symm_apply]
  exact hij

/-- All n, with the unrounded logarithm and leading constant one. -/
theorem all_n (n : ℕ) :
    ∃ t : Tree n, Sorts.{u} t ∧
      (t.height : ℝ) ≤ Real.logb 2 (n.factorial:ℝ) + (n:ℝ)^(1-1/10^36 : ℝ) := by
  obtain ⟨t,ht,hb⟩ := Sorting.uniform_sort n
  exact ⟨translate t,translate_sorts ht,by rw [height_translate];exact hb⟩

theorem solution : Question.{u} := by
  refine ⟨Sorting.Fixed.delta,1,0,Sorting.Fixed.delta_pos,Sorting.Fixed.delta_lt,
    zero_lt_one,?_⟩
  intro n _
  obtain ⟨t,ht,hb⟩ := all_n.{u} n
  refine ⟨t,ht,hb.trans ?_⟩
  rw [one_mul]
  exact add_le_add (Nat.le_ceil _) le_rfl

end ComparisonSorting
