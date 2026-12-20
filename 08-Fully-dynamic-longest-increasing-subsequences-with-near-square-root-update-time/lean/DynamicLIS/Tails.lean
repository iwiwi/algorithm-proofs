module

public import DynamicLIS.Spec

@[expose] public section

/-!
The semantic ordered set is a strictly sorted list. Later, updates, ranks
and selection on such lists are charged ordered-set instructions. The
proofs here unfold those instructions without assumptions about LIS.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace DynamicLIS
variable {α : Type} [LT α] [LE α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
    [DecidableLT α] [DecidableLE α]

abbrev Sorted (t : List α) := t.Pairwise (· < ·)

theorem lt_trans {a b c : α} (h : a < b) (g : b < c) : a < c :=
  Std.lt_of_lt_of_le h (Std.le_of_lt g)

theorem irref (x : α) : ¬x < x := Std.not_lt.mpr (Std.le_refl x)

theorem ne_lt {x y : α} (h : x ≤ y) (g : x ≠ y) : x < y :=
  (Std.LawfulOrderLT.lt_iff x y).mpr ⟨h, fun h' => g (Std.le_antisymm h h')⟩

theorem casesLT (x y : α) : x < y ∨ y ≤ x :=
  if h : x < y then .inl h else .inr (Std.not_lt.mp h)

theorem casesLE (x y : α) : x ≤ y ∨ y < x :=
  (casesLT y x).symm

theorem casesCmp (x y : α) : x < y ∨ x = y ∨ y < x := by
  rcases casesLT x y with h|h
  · exact .inl h
  · by_cases he : x = y
    · exact .inr (.inl he)
    · exact .inr (.inr (ne_lt h (Ne.symm he)))

/-- A downward-closed set of keys, e.g. all keys, < x or ≤ y. -/
structure Cut (α : Type) [LT α] where
  test : α → Bool
  down : ∀ {a b}, a < b → test b → test a

def Cut.all : Cut α := ⟨fun _ => true, fun _ _ => rfl⟩
def Cut.lt (b : α) : Cut α :=
  ⟨fun a => decide (a < b), fun h g => decide_eq_true (lt_trans h (of_decide_eq_true g))⟩
def Cut.le (b : α) : Cut α :=
  ⟨fun a => decide (a ≤ b), fun h g =>
    decide_eq_true (Std.le_trans (Std.le_of_lt h) (of_decide_eq_true g))⟩

@[simp] theorem Cut.all_test (x : α) : (Cut.all : Cut α).test x = true := rfl
@[simp] theorem Cut.lt_test (x y : α) : (Cut.lt y).test x = true ↔ x < y :=
  decide_eq_true_iff
@[simp] theorem Cut.le_test (x y : α) : (Cut.le y).test x = true ↔ x ≤ y :=
  decide_eq_true_iff

theorem Cut.down_le (p : Cut α) {x y : α} (h : x ≤ y) (hp : p.test y) : p.test x := by
  by_cases he : x = y
  · exact he ▸ hp
  · exact p.down (ne_lt h he) hp

def rank (t : List α) (p : Cut α) := (t.filter p.test).length

@[simp] theorem rank_nil (p : Cut α) : rank [] p = 0 := rfl
@[simp] theorem rank_all (t : List α) : rank t .all = t.length := by
  exact congrArg List.length (List.filter_eq_self.mpr fun _ _ => rfl)

theorem rank_cons (x : α) (t : List α) (p : Cut α) :
    rank (x::t) p = rank t p + if p.test x then 1 else 0 := by
  cases h : p.test x <;> simp [rank,h]

@[simp] theorem rank_append (s t : List α) (p : Cut α) :
    rank (s ++ t) p = rank s p + rank t p := by simp [rank]

theorem rank_of_all {t : List α} {p : Cut α} (h : ∀ x ∈ t, p.test x = true) :
    rank t p = t.length :=
  congrArg List.length (List.filter_eq_self.mpr h)

theorem rank_zero {t : List α} {p : Cut α} (h : ∀ x ∈ t, ¬p.test x = true) :
    rank t p = 0 := by simp [rank, List.filter_eq_nil_iff.mpr h]

theorem rank_mono {p q : Cut α} (t : List α) (h : ∀ x ∈ t, p.test x → q.test x) :
    rank t p ≤ rank t q := by
  induction t with
  | nil => simp
  | cons a t ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    have := ih h.2
    have := h.1
    simp only [rank_cons]
    split <;> split <;> first | omega | contradiction | grind

theorem rank_le_length (t : List α) (p : Cut α) : rank t p ≤ t.length :=
  List.length_filter_le _ _

/-- Replace the first key ≥ x by x. -/
def push : List α → α → List α
  | [], x => [x]
  | a::t, x => if a < x then a :: push t x else x :: t

def run (t w : List α) := w.foldl push t
def tails (w : List α) := run [] w

@[simp] theorem run_nil (t : List α) : run t [] = t := rfl
@[simp] theorem run_cons (t : List α) (a : α) (w : List α) :
    run t (a::w) = run (push t a) w := rfl
@[simp] theorem run_append (t u w : List α) :
    run t (u ++ w) = run (run t u) w := List.foldl_append

theorem mem_push {z x : α} {t : List α} (h : z ∈ push t x) : z = x ∨ z ∈ t := by
  induction t with
  | nil => simpa [push] using h
  | cons a t ih =>
    rw [push] at h
    split at h <;> simp only [List.mem_cons] at * <;> grind

theorem mem_run {z : α} {t w : List α} (h : z ∈ run t w) : z ∈ t ∨ z ∈ w := by
  induction w generalizing t with
  | nil => exact .inl h
  | cons a w ih =>
    rw [run_cons] at h
    rcases ih h with h|h
    · rcases mem_push h with h|h
      · exact .inr (List.mem_cons.mpr (.inl h))
      · exact .inl h
    · exact .inr (List.mem_cons_of_mem _ h)

theorem push_sorted (x : α) {t : List α} (h : Sorted t) : Sorted (push t x) := by
  induction t with
  | nil => simp [push,Sorted]
  | cons a t ih =>
    obtain ⟨ha,ht⟩ := List.pairwise_cons.mp h
    rw [push]
    split
    · refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ih ht⟩
      rcases mem_push hz with rfl|hm
      · assumption
      · exact ha _ hm
    · rename_i hn
      exact List.pairwise_cons.mpr ⟨fun z hz => Std.lt_of_le_of_lt
        (Std.not_lt.mp hn) (ha z hz), ht⟩

theorem run_sorted {t : List α} (ht : Sorted t) (w : List α) : Sorted (run t w) := by
  induction w generalizing t with
  | nil => exact ht
  | cons x w ih => exact ih (push_sorted x ht)

theorem tails_sorted (w : List α) : Sorted (tails w) := run_sorted .nil w

theorem rank_push {t : List α} (ht : Sorted t) (x : α) (p : Cut α) :
    rank (push t x) p =
      if p.test x then max (rank t p) (rank t (.lt x) + 1) else rank t p := by
  induction t with
  | nil => simp [push,rank_cons]
  | cons a t ih =>
    obtain ⟨ha,ht'⟩ := List.pairwise_cons.mp ht
    rw [push]
    split
    · rename_i hax
      simp only [rank_cons, ih ht', Cut.lt_test, ite_eq_left hax]
      by_cases hx : p.test x = true
      · simp only [hx, p.down hax hx, ite_true]
        omega
      · simp [hx]
    · rename_i hax
      have ha' : a < x → False := hax
      have hzero : rank t (.lt x) = 0 := by
        refine rank_zero fun y hy hh => ?_
        exact ha' (lt_trans (ha _ hy) ((Cut.lt_test _ _).mp hh))
      simp only [rank_cons, Cut.lt_test, hzero, ite_eq_right hax]
      by_cases hx : p.test x = true
      · simp only [hx, ite_true]
        split
        · omega
        · rename_i hn
          have hz : rank t p = 0 := rank_zero fun y hy hp => hn (p.down (ha _ hy) hp)
          omega
      · have hn : ¬p.test a = true := fun hp => hx (p.down_le (Std.not_lt.mp hax) hp)
        simp [hx, hn]

end DynamicLIS
