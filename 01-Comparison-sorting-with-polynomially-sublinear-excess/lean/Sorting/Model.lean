module

public import Sorting.Tree
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Sorting orders, promises, and information bounds

A hidden order assigns its rank to every label.  All permutations are admitted.
The comparison interface enforces that two *different* labels are tested.
-/

namespace Sorting

abbrev Rank (n : ℕ) := Equiv.Perm (Fin n)

structure Pair (n : ℕ) where
  left : Fin n
  right : Fin n
  different : left ≠ right

abbrev SortTree (n : ℕ) := Tree (Pair n) (Rank n)
abbrev Promise (n : ℕ) := Rank n → Prop

variable {n : ℕ}

def answer (r : Rank n) (q : Pair n) : Bool := decide (r q.left < r q.right)

def Correct (t : SortTree n) : Prop := ∀ r, t.run (answer r) = r

/-- Natural ceiling log; below it will also be identified with the real ceiling. -/
def info (n : ℕ) : ℕ := Nat.clog 2 n.factorial

/-- Worst-case comparison budget on a set of possible inputs. -/
def CanSort (P : Promise n) (b : ℝ) : Prop :=
  ∃ t : SortTree n, ∀ r, P r → t.run (answer r) = r ∧ (t.depth (answer r) : ℝ) ≤ b

theorem CanSort.mono {P Q : Promise n} {b c : ℝ} (h : CanSort P b)
    (hP : ∀ r, Q r → P r) (hbc : b ≤ c) : CanSort Q c := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t, fun r hr => ⟨(ht r (hP r hr)).1, (ht r (hP r hr)).2.trans hbc⟩⟩

theorem CanSort.empty {P : Promise n} {b : ℝ} (h : ¬ ∃ r, P r) :
    CanSort P b :=
  ⟨.leaf (Equiv.refl _), fun r hr => (h ⟨r, hr⟩).elim⟩

theorem CanSort.test {P : Promise n} {b : ℝ} (q : Pair n)
    (hl : CanSort (fun r => P r ∧ r q.left < r q.right) b)
    (hr : CanSort (fun r => P r ∧ ¬ r q.left < r q.right) b) :
    CanSort P (b+1) := by
  obtain ⟨l, hl⟩ := hl
  obtain ⟨u, hu⟩ := hr
  refine ⟨.ask q l u, fun r hr => ?_⟩
  by_cases h : r q.left < r q.right
  · obtain ⟨hc,hd⟩ := hl r ⟨hr,h⟩
    have ha : answer r q = true := by simp [answer,h]
    simp only [Tree.run, Tree.depth, ha, ite_true, Nat.cast_add, Nat.cast_one]
    exact ⟨hc, add_le_add_left hd _⟩
  · obtain ⟨hc,hd⟩ := hu r ⟨hr,h⟩
    have ha : answer r q = false := by simp [answer,h]
    simp only [Tree.run, Tree.depth, ha, Bool.false_eq_true, ite_false, Nat.cast_add, Nat.cast_one]
    exact ⟨hc, add_le_add_left hd _⟩

theorem CanSort.uniform {b : ℝ} (h : CanSort (n := n) (fun _ => True) b) :
    ∃ t : SortTree n, Correct t ∧ (t.height : ℝ) ≤ b := by
  obtain ⟨t,h⟩ := h
  have hb := (Nat.cast_nonneg (α := ℝ) _).trans (h (Equiv.refl _) trivial).2
  let d : Rank n := Equiv.refl _
  refine ⟨t.cut d ⌊b⌋₊, ?_, ?_⟩
  · intro r
    rw [Tree.run_cut d _ _ t (Nat.le_floor (h r trivial).2)]
    exact (h r trivial).1
  · exact (Nat.cast_le.mpr (Tree.height_cut d _ t)).trans (Nat.floor_le hb)

theorem Correct.lower {t : SortTree n} (h : Correct t) : info n ≤ t.height := by
  classical
  have all : t.outputs.toFinset = Finset.univ := by
    ext r
    simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
    simpa only [h r] using t.mem_outputs (answer r)
  apply (Nat.clog_le_iff_le_pow (b := 2) (by decide)).mpr
  have h' := (List.toFinset_card_le t.outputs).trans t.outputs_length
  simpa only [all, Finset.card_univ, Fintype.card_perm, Fintype.card_fin] using h'

noncomputable def lg (x : ℝ) := Real.logb 2 x

theorem lg_two_pow (k : ℕ) : lg ((2 : ℝ) ^ k) = k := by
  rw [lg, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

theorem lg_mono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : lg x ≤ lg y :=
  Real.logb_le_logb_of_le (by norm_num) hx h

theorem lg_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ lg x :=
  Real.logb_nonneg (by norm_num) hx

theorem clog_eq_ceiling {k : ℕ} (hk : 0 < k) :
    Nat.clog 2 k = ⌈lg k⌉₊ := by
  apply le_antisymm
  · rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
    have h := Nat.le_ceil (lg k)
    rw [← lg_two_pow ⌈lg k⌉₊] at h
    have h' : (k : ℝ) ≤ 2 ^ ⌈lg k⌉₊ :=
      (Real.logb_le_logb (by norm_num : (1:ℝ)<2) (by positivity : (0:ℝ)<k)
        (by positivity : (0:ℝ)<2 ^ ⌈lg k⌉₊)).mp h
    exact_mod_cast h'
  · rw [Nat.ceil_le, ← lg_two_pow (Nat.clog 2 k)]
    apply lg_mono (by positivity)
    exact_mod_cast (Nat.le_pow_clog (by decide : 1 < 2) k)

theorem info_eq (n : ℕ) : info n = ⌈lg n.factorial⌉₊ :=
  clog_eq_ceiling (Nat.factorial_pos _)

end Sorting
