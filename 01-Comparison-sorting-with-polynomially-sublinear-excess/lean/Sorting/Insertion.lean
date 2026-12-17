module

public import Sorting.Chain

@[expose] public section

/-!
# Finishing a batch and the elementary factorial bound
-/

namespace Sorting
open Finset
noncomputable section

variable {n : ℕ} {P Q : Promise n} {s u : Finset (Fin n)} {x y : Fin n}

theorem gap_insert (s : Finset (Fin n)) (x y : Fin n) (r : Rank n) :
    gap s x r ≤ gap (insert y s) x r ∧ gap (insert y s) x r ≤ gap s x r + 1 := by
  unfold gap
  rw [filter_insert]
  split
  · exact ⟨card_le_card (subset_insert _ _), card_insert_le _ _⟩
  · omega

/-- Gap window already padded for insertion of the other m−1 batch items. -/
def Window (P : Promise n) (s : Finset (Fin n)) (x : Fin n) (k m : ℕ) : Prop :=
  ∃ a : ℕ, ∀ r, P r → a ≤ gap s x r ∧ gap s x r + m ≤ a + 2^k

theorem Window.weaken {k m : ℕ} (w : Window P s x k m) (h : ∀ r, Q r → P r) :
    Window Q s x k m := by
  obtain ⟨a,ha⟩ := w
  exact ⟨a,fun r hr => ha r (h r hr)⟩

theorem Window.insert {k m : ℕ} (w : Window P s x k (m+1)) (y : Fin n) :
    Window P (insert y s) x k m := by
  obtain ⟨a,ha⟩ := w
  refine ⟨a,fun r hr => ?_⟩
  have h := ha r hr
  have h' := gap_insert s x y r
  omega

theorem Window.of_real {k m : ℕ} {a L : ℝ} (ha : 0 ≤ a)
    (hc : ∀ r, P r → a ≤ (gap s x r : ℝ) ∧ (gap s x r : ℝ) ≤ a + L)
    (h : L + m + 1 ≤ (2:ℝ)^k) :
    Window P s x k m := by
  refine ⟨⌊a⌋₊, fun r hr => ?_⟩
  obtain ⟨hl,hu⟩ := hc r hr
  refine ⟨Nat.cast_le.mp ((Nat.floor_le ha).trans hl),?_⟩
  have he : (gap s x r : ℝ) + m ≤ ⌊a⌋₊ + (2:ℝ)^k := by
    linarith [Nat.lt_floor_add_one a]
  exact_mod_cast he

/-- The finishing searches are made against a growing chain. The initial
windows may refer to the same fixed reference chain, in any insertion order. -/
theorem insert_many (hd : Disjoint s u) (hs : Known P s)
    (k : Fin n → ℕ) (hw : ∀ x ∈ u, Window P s x (k x) u.card)
    {b : ℝ} (cont : ∀ Q : Promise n, (∀ r, Q r → P r) → Known Q (s ∪ u) → CanSort Q b) :
    CanSort P (b + ∑ x ∈ u, (k x : ℝ)) := by
  induction u using Finset.induction_on generalizing s P with
  | empty =>
    simp only [sum_empty, add_zero]
    exact cont P (fun _ h => h) (by simpa)
  | @insert x u hx ih =>
    obtain ⟨hxs,hdis⟩ := disjoint_insert_right.mp hd
    simp only [card_insert_of_notMem hx] at hw
    rw [sum_insert hx, add_comm (k x : ℝ), ← add_assoc]
    obtain ⟨a,ha⟩ := hw x (mem_insert_self _ _)
    apply insert_budget hxs (k x) P hs a
    · intro r hr
      have h := ha r hr
      omega
    · intro Q hQ hsQ
      apply ih (disjoint_insert_left.mpr ⟨hx,hdis⟩) hsQ
      · intro y hy
        exact ((hw y (mem_insert_of_mem hy)).insert x).weaken hQ
      · intro R hR hsR
        apply cont R (fun r hr => hQ r (hR r hr))
        rwa [union_insert, ← insert_union]

def ent (j : ℕ) : ℝ := lg j.factorial

@[simp] theorem ent_zero : ent 0 = 0 := by simp [ent,lg]

theorem ent_succ (j : ℕ) : ent (j+1) = ent j + lg (j+1 : ℝ) := by
  rw [ent, ent, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have h : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
  rw [lg, Real.logb_mul (by positivity) h, add_comm]
  rfl

theorem ent_batch (j m : ℕ) : ent j + m * lg (j+1 : ℝ) ≤ ent (j + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, ← Nat.add_assoc j m 1, ent_succ, add_mul, one_mul, ← add_assoc]
    apply add_le_add ih
    apply lg_mono (by positivity)
    push_cast
    linarith [(Nat.cast_nonneg (α := ℝ) m)]

theorem insert_one {b : ℝ} (hx : x ∉ s) (hs : Known P s)
    (cont : ∀ Q : Promise n, (∀ r, Q r → P r) → Known Q (insert x s) → CanSort Q b) :
    CanSort P (b + lg (s.card + 1 : ℝ) + 1) := by
  apply (insert_budget hx (Nat.clog 2 (s.card+1)) P hs 0 ?_ cont).mono (fun _ h => h)
  · rw [clog_eq_ceiling (Nat.succ_pos _), Nat.cast_succ]
    have h : 0 ≤ lg (s.card + 1 : ℝ) := lg_nonneg (by simp)
    linarith [Nat.ceil_lt_add_one h]
  · intro r _
    simp only [zero_add, zero_le, true_and]
    exact lt_of_lt_of_le (Nat.lt_succ_of_le (gap_le_card _ _ _)) (Nat.le_pow_clog (by decide) _)

theorem card_le_n (s : Finset (Fin n)) : s.card ≤ n := by
  simpa using s.card_le_univ

theorem outside {s : Finset (Fin n)} (h : s.card < n) : ∃ x, x ∉ s := by
  by_contra! hn
  have he : s = univ := eq_univ_iff_forall.mpr hn
  simp [he] at h

/-- Uniform elementary upper bound on any promise with a known chain. -/
theorem binary {P : Promise n} {s : Finset (Fin n)} (hs : Known P s) :
    CanSort P (ent n - ent s.card + (n - s.card : ℝ)) := by
  induction hd : n - s.card using Nat.strong_induction_on generalizing P s with
  | ind d ih =>
    rcases (card_le_n s).eq_or_lt with h|h
    · have hc := eq_univ_of_card s (by simpa using h)
      have hfin : Known P univ := hc ▸ hs
      simpa only [h, sub_self, add_zero] using
        (show CanSort P (ent n - ent n + (n - n : ℝ)) from by simpa using hfin.finish)
    · obtain ⟨x,hx⟩ := outside h
      have hc := card_insert_of_notMem hx
      have ht : n - (insert x s).card < d := by omega
      apply CanSort.mono (insert_one (b := ent n - ent (insert x s).card +
        (n - (insert x s).card : ℝ)) hx hs ?_) (fun _ h => h)
      · rw [hc, ent_succ, Nat.cast_succ]
        linarith
      · exact fun Q _ hQ => ih _ ht hQ rfl

theorem exists_sort (n : ℕ) : ∃ h : ℕ, ∃ t : SortTree n, Correct t ∧ t.height = h := by
  obtain ⟨t,ht,_⟩ := (binary (known_empty (n := n) (fun _ => True))).uniform
  exact ⟨_,t,ht,rfl⟩

open Classical in
def S (n : ℕ) := Nat.find (exists_sort n)

def D (n : ℕ) := S n - info n

theorem attained (n : ℕ) : ∃ t : SortTree n, Correct t ∧ t.height = S n := by
  classical
  exact Nat.find_spec (exists_sort n)

theorem info_le_S (n : ℕ) : info n ≤ S n := by
  obtain ⟨t,ht,e⟩ := attained n
  exact e ▸ ht.lower

theorem S_le {t : SortTree n} (ht : Correct t) : S n ≤ t.height := by
  classical
  exact Nat.find_min' (exists_sort n) ⟨t,ht,rfl⟩

theorem excess_le {c : ℝ} (h : CanSort (n := n) (fun _ => True) (ent n + c)) :
    (D n : ℝ) ≤ c := by
  obtain ⟨t,ht,he⟩ := h.uniform
  have hS : (S n : ℝ) ≤ (t.height : ℝ) := by exact_mod_cast S_le ht
  have hI : ent n ≤ (info n : ℝ) := by rw [info_eq]; exact Nat.le_ceil _
  rw [D, Nat.cast_sub (info_le_S n)]
  linarith

theorem D_le_n (n : ℕ) : D n ≤ n := by
  have h : CanSort (n := n) (fun _ => True) (ent n + (n:ℝ)) := by
    simpa using binary (known_empty (n := n) (fun _ => True))
  exact_mod_cast excess_le h

end
end Sorting
