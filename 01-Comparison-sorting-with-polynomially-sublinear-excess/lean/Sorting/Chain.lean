module

public import Sorting.Model

@[expose] public section

/-!
# A sorted reference set and bounded binary insertion

The promise may include arbitrary additional information. The premise for an
insertion only requires an interval containing all possible gap numbers.
-/

namespace Sorting
open Finset

variable {n : ℕ}

def gap (s : Finset (Fin n)) (x : Fin n) (r : Rank n) : ℕ :=
  (s.filter fun y => r y < r x).card

/-- All hidden orders still possible have the same restriction to s. -/
def Known (P : Promise n) (s : Finset (Fin n)) : Prop :=
  ∀ r, P r → ∀ r', P r' → ∀ i ∈ s, ∀ j ∈ s, (r i < r j ↔ r' i < r' j)

theorem Known.weaken {P Q : Promise n} {s : Finset (Fin n)} (hs : Known P s)
    (h : ∀ r, Q r → P r) : Known Q s :=
  fun r hr r' hr' => hs r (h r hr) r' (h r' hr')

theorem known_empty (P : Promise n) : Known P ∅ := by simp [Known]

theorem gap_le_card (s : Finset (Fin n)) (x : Fin n) (r : Rank n) :
    gap s x r ≤ s.card := card_filter_le _ _

theorem gap_lt_card {s : Finset (Fin n)} {x : Fin n} (hx : x ∈ s) (r : Rank n) :
    gap s x r < s.card :=
  card_lt_card (filter_ssubset.mpr ⟨x,hx,lt_irrefl _⟩)

theorem gap_mono (s : Finset (Fin n)) {x y : Fin n} {r : Rank n} (h : r x ≤ r y) :
    gap s x r ≤ gap s y r := by
  apply card_le_card
  exact fun _ hi => mem_filter.mpr ⟨(mem_filter.mp hi).1, (mem_filter.mp hi).2.trans_le h⟩

theorem gap_lt_iff {s : Finset (Fin n)} {x y : Fin n} (hx : x ∈ s) (r : Rank n) :
    gap s x r < gap s y r ↔ r x < r y := by
  constructor
  · exact fun h => lt_of_not_ge (fun h' => not_le.mpr h (gap_mono s h'))
  · intro h
    apply card_lt_card
    refine ⟨fun _ hi => mem_filter.mpr ⟨(mem_filter.mp hi).1, (mem_filter.mp hi).2.trans h⟩, ?_⟩
    intro hsub
    exact (lt_irrefl (r x)) (mem_filter.mp (hsub (show x ∈ s.filter (fun i => r i < r y)
      from mem_filter.mpr ⟨hx,h⟩))).2

theorem gap_surj (s : Finset (Fin n)) (r : Rank n) (k : ℕ) (hk : k < s.card) :
    ∃ x ∈ s, gap s x r = k := by
  have hh : s.image (fun x => gap s x r) = range s.card := by
    apply eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (gap_lt_card hx r)
    · rw [card_range, card_image_iff.mpr]
      intro x hx y hy he
      apply r.injective
      rcases lt_trichotomy (r x) (r y) with h|h|h
      · exact False.elim ((gap_lt_iff hx r |>.mpr h).ne he)
      · exact h
      · exact False.elim ((gap_lt_iff hy r |>.mpr h).ne he.symm)
  exact mem_image.mp (hh.symm ▸ mem_range.mpr hk : k ∈ s.image (fun x => gap s x r))

theorem gap_univ (x : Fin n) (r : Rank n) : gap univ x r = (r x).val := by
  have h : (univ.filter fun y => r y < r x).image r = Iio (r x) := by
    ext i
    simp only [mem_image, mem_filter, mem_univ, true_and, mem_Iio]
    exact ⟨fun ⟨y,hy,he⟩ => he ▸ hy, fun hi =>
      ⟨r.symm i, by simpa using hi, r.apply_symm_apply i⟩⟩
  rw [gap, ← card_image_of_injective _ r.injective, h, Fin.card_Iio]

theorem Known.gap_eq {s : Finset (Fin n)} {P : Promise n} (hs : Known P s)
    {r r' : Rank n} (hr : P r) (hr' : P r') {x : Fin n} (hx : x ∈ s) :
    gap s x r = gap s x r' := by
  unfold gap
  rw [filter_congr (fun y hy => hs r hr r' hr' y hy x hx)]

theorem Known.insert {s : Finset (Fin n)} {P : Promise n} (hs : Known P s)
    {x : Fin n} (he : ∀ r, P r → ∀ r', P r' → gap s x r = gap s x r') :
    Known P (insert x s) := by
  intro r hr r' hr' i hi j hj
  have hcmp (z : Fin n) (hz : z ∈ s) : r z < r x ↔ r' z < r' x := by
    rw [← gap_lt_iff hz, ← gap_lt_iff hz, hs.gap_eq hr hr' hz, he r hr r' hr']
  rcases mem_insert.mp hi with rfl|ihs <;> rcases mem_insert.mp hj with rfl|jhs
  · simp
  · rw [← not_le, ← not_le, le_iff_lt_or_eq, le_iff_lt_or_eq, hcmp _ jhs]
    simp
  · exact hcmp _ ihs
  · exact hs r hr r' hr' i ihs j jhs

theorem Known.finish {P : Promise n} (hs : Known P univ) : CanSort P 0 := by
  by_cases h : ∃ r, P r
  · obtain ⟨r,hr⟩ := h
    refine ⟨.leaf r, fun r' hr' => ⟨?_, by simp [Tree.depth]⟩⟩
    change r = r'
    ext i
    rw [← gap_univ, ← gap_univ]
    exact hs.gap_eq hr hr' (mem_univ _)
  · exact CanSort.empty h

/-- An interval of at most 2^k gap numbers can be resolved in k comparisons.
The continuation need only handle a promise on which the inserted set is known. -/
theorem insert_budget {s : Finset (Fin n)} {x : Fin n} (hx : x ∉ s)
    {b : ℝ} (k : ℕ) (P : Promise n) (hs : Known P s) (a : ℕ)
    (win : ∀ r, P r → a ≤ gap s x r ∧ gap s x r < a + 2^k)
    (cont : ∀ Q : Promise n, (∀ r, Q r → P r) → Known Q (insert x s) → CanSort Q b) :
    CanSort P (b + k) := by
  induction k generalizing P a with
  | zero =>
    simp only [Nat.cast_zero, add_zero]
    apply cont P (fun _ h => h)
    apply hs.insert
    intro r hr r' hr'
    have h := win r hr
    have h' := win r' hr'
    simp only [pow_zero] at h h'
    omega
  | succ k ih =>
    have hpow : 0 < (2:ℕ)^k := by positivity
    let m := a + 2^k - 1
    by_cases hp : ∃ r, P r
    · obtain ⟨r₀,h₀⟩ := hp
      rcases lt_or_ge m s.card with hm|hm
      · obtain ⟨y,hy,hg⟩ := gap_surj s r₀ m hm
        let q : Pair n := ⟨y,x,fun h => hx (h ▸ hy)⟩
        have ht (r : Rank n) (hr : P r) : r y < r x ↔ m < gap s x r := by
          rw [← gap_lt_iff hy, hs.gap_eq hr h₀ hy, hg]
        rw [Nat.cast_succ, ← add_assoc]
        apply CanSort.test q
        · apply ih _ (hs.weaken fun _ h => h.1) (a + 2^k)
          · intro r hr
            have hu := win r hr.1
            have hv := (ht r hr.1).mp hr.2
            rw [pow_succ] at hu
            unfold m at *
            omega
          · exact fun Q h hQ => cont Q (fun r hr => (h r hr).1) hQ
        · apply ih _ (hs.weaken fun _ h => h.1) a
          · intro r hr
            have hu := win r hr.1
            have hv : ¬ m < gap s x r := fun hh => hr.2 ((ht r hr.1).mpr hh)
            unfold m at *
            omega
          · exact fun Q h hQ => cont Q (fun r hr => (h r hr).1) hQ
      · refine CanSort.mono (ih P hs a ?_ cont) (fun _ h => h) (by push_cast; linarith)
        intro r hr
        have h := win r hr
        have hv := gap_le_card s x r
        unfold m at *
        omega
    · exact CanSort.empty hp

end Sorting
