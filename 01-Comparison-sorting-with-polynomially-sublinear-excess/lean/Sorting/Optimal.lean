module

public import Sorting.Solution

@[expose] public section

/-!
# Worst input, optimal height, and the excess

Here a cost is defined by running the label tree on an actual input. The
bound is quantified over all injective arrays in all ordered types in the
chosen universe. We identify the optimum of this model with Sorting.S.
-/

namespace ComparisonSorting
universe u

variable {n : ℕ} {α : Type u} [LinearOrder α]

def Tree.cost (x : Fin n → α) : Tree n → ℕ
  | .leaf _ => 0
  | .compare i j _ yes no => (if x i < x j then yes.cost x else no.cost x) + 1

theorem Tree.cost_le_height (x : Fin n → α) (t : Tree n) : t.cost x ≤ t.height := by
  induction t with
  | leaf => exact le_rfl
  | compare _ _ _ _ _ hl hr =>
    simp only [cost, height]
    split <;> omega

def Within (t : Tree n) (h : ℕ) : Prop :=
  ∀ {β : Type u} [LinearOrder β] (x : Fin n → β), Function.Injective x → t.cost x ≤ h

/-- Read the output convention in reverse to recover the ranks. -/
def toRanks : Tree n → Sorting.SortTree n
  | .leaf labels => .leaf labels.symm
  | .compare i j hd yes no => .ask ⟨i,j,hd⟩ (toRanks yes) (toRanks no)

def lifted (r : Sorting.Rank n) (i : Fin n) : ULift.{u} (Fin n) := ⟨r i⟩

theorem lifted_injective (r : Sorting.Rank n) : Function.Injective (lifted.{u} r) :=
  ULift.up_injective.comp r.injective

theorem model (t : Tree n) (r : Sorting.Rank n) :
    (toRanks t).run (Sorting.answer r) = (t.run (lifted.{u} r)).symm ∧
    (toRanks t).depth (Sorting.answer r) = t.cost (lifted.{u} r) := by
  induction t with
  | leaf => exact ⟨rfl,rfl⟩
  | compare _ _ _ _ _ hl hr =>
    simp only [toRanks, Sorting.Tree.run, Sorting.Tree.depth, Sorting.answer,
      decide_eq_true_eq, Tree.run, Tree.cost, lifted, ULift.up_lt]
    split
    · exact ⟨hl.1,congrArg Nat.succ hl.2⟩
    · exact ⟨hr.1,congrArg Nat.succ hr.2⟩

theorem Sorts.ranks {t : Tree n} (ht : Sorts.{u} t) : Sorting.Correct (toRanks t) := by
  intro r
  rw [(model.{u} t r).1]
  let p := t.run (lifted.{u} r)
  have h : StrictMono (fun i => r (p i)) := ht (lifted.{u} r) (lifted_injective r)
  change p.symm = r
  apply Equiv.ext
  intro i
  apply p.injective
  rw [Equiv.apply_symm_apply]
  have hr : r (p (r i)) = r i := le_antisymm h.apply_le h.le_apply
  exact (r.injective hr).symm

/-- Restrict a worst-input bound to rank inputs and cut all deeper paths. -/
theorem optimal_le {t : Tree n} {h : ℕ} (ht : Sorts.{u} t) (hc : Within.{u} t h) :
    Sorting.S n ≤ h := by
  let d : Sorting.Rank n := Equiv.refl _
  apply le_trans _ (Sorting.Tree.height_cut d h (toRanks t))
  apply Sorting.S_le
  intro r
  have hr : (toRanks t).depth (Sorting.answer r) ≤ h :=
    (model.{u} t r).2.trans_le (hc _ (lifted_injective r))
  rw [Sorting.Tree.run_cut _ _ _ _ hr, ht.ranks r]

theorem optimal_iff (n h : ℕ) :
    Sorting.S n ≤ h ↔ ∃ t : Tree n, Sorts.{u} t ∧ Within.{u} t h := by
  refine ⟨fun hs => ?_, fun ⟨_,ht,hc⟩ => optimal_le ht hc⟩
  obtain ⟨t,ht,he⟩ := Sorting.attained n
  refine ⟨translate t, translate_sorts ht, ?_⟩
  intro β inst x _
  exact ((translate t).cost_le_height x).trans ((height_translate t).trans_le (he.trans_le hs))

theorem minimum (n : ℕ) :
    IsLeast {h | ∃ t : Tree n, Sorts.{u} t ∧ Within.{u} t h} (Sorting.S n) :=
  ⟨(optimal_iff n _).mp le_rfl, fun h => (optimal_iff n h).mpr⟩

theorem exact_excess (n : ℕ) :
    (Sorting.D n:ℝ) = (Sorting.S n:ℝ) - (⌈Real.logb 2 (n.factorial:ℝ)⌉₊:ℝ) := by
  rw [Sorting.D, Nat.cast_sub (Sorting.info_le_S n), Sorting.info_eq]
  rfl

/-- The exact optimum minus the real-valued ceiling, for every n. -/
theorem bound (n : ℕ) :
    (Sorting.S n:ℝ) - (⌈Real.logb 2 (n.factorial:ℝ)⌉₊:ℝ) ≤
      (n:ℝ)^(1-1/10^36 : ℝ) :=
  (exact_excess n).symm.trans_le (Sorting.uniform_excess n)

end ComparisonSorting
