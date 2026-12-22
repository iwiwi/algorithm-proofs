module

public import RangeMode.Threshold

@[expose] public section

/-! Merge the small-frequency threshold table with a maximum on a list
of heavy keys. Empty lists of heavy keys can be padded with an arbitrary
word. Membership is proved for the final result even when that word never
occurs. No assumption that the argmax is unique. -/

namespace RangeMode

abbrev Keys := Nat → Nat

/-- A rectangular table of prefix counts, indexed by key number. -/
abbrev Prefixes := Nat → Nat → Nat

def prefixCount (A : List Nat) (keys : Keys) : Prefixes :=
  fun i j => (A.take j).count (keys i)

def score (P : Prefixes) (l r i : Nat) := P i r - P i l

theorem score_count {A : List Nat} (keys : Keys) {l r : Nat} (hlr : l ≤ r) (i : Nat) :
    score (prefixCount A keys) l r i = (slice A l r).count (keys i) := by
  unfold score prefixCount slice
  have e : A.take r = A.take l ++ (A.drop l).take (r-l) := by
    rw [← List.take_add, Nat.add_sub_of_le hlr]
  rw [e, List.count_append, Nat.add_sub_cancel_left]

theorem slice_count_bound {A : List Nat} (l r x : Nat) :
    (slice A l r).count x ≤ A.count x := by
  exact Nat.le_trans ((List.take_sublist _ _).count_le x) ((List.drop_sublist _ _).count_le x)

def Covers (A : List Nat) (keys : Keys) (g b : Nat) : Prop :=
  ∀ x, 2^g < A.count x → ∃ i < 2^b, keys i = x

def merge (row : Threshold.Row) (keys : Keys) (P : Prefixes)
    (g l r high : Nat) : Work Nat :=
  if 2^g < score P l r high then ⟨keys high, 14⟩
  else Work.charge 14 (Threshold.lookup row g (r-l))

theorem merge_correct {A : List Nat} {keys : Keys} {g b l r high : Nat}
    {row : Threshold.Row}
    (hlr : l < r) (hr : r ≤ A.length) (cov : Covers A keys g b)
    (hrow : ∀ i < 2^g, row i = Threshold.column (A.drop l) i)
    (maximal : ∀ i < 2^b, score (prefixCount A keys) l r i ≤
      score (prefixCount A keys) l r high) :
    Exact A l r (merge row keys (prefixCount A keys) g l r high).val := by
  have hu : ∀ x, (slice A l r).count x ≤ 2^g ∨
      (slice A l r).count x ≤ score (prefixCount A keys) l r high := by
    intro x
    by_cases hx : (slice A l r).count x ≤ 2^g
    · exact Or.inl hx
    · have hm := slice_count_bound (A := A) l r x
      obtain ⟨i,hi,rfl⟩ := cov x (by omega)
      exact Or.inr (by rw [← score_count keys (Nat.le_of_lt hlr) i]; exact maximal i hi)
  refine ⟨hlr, hr, ?_⟩
  unfold merge
  split
  · rename_i hbig
    have hs := score_count (A := A) keys (Nat.le_of_lt hlr) high
    apply mode_of_positive
    · exact Nat.lt_of_le_of_lt (Nat.zero_le (2^g)) (by rwa [← hs])
    · intro x
      have hx := hu x
      dsimp; omega
  · rename_i hsmall
    have hh := Threshold.lookup_spec hrow (len := r-l) (by omega)
      (by rw [List.length_drop]; omega)
    refine mode_of_positive hh.1 ?_
    intro x
    have hx := hu x
    have ht : (slice A l r).count x ≤ 2^g := by omega
    have hy : min (2^g) ((slice A l r).count x) ≤
        (slice A l r).count (Threshold.lookup row g (r-l)).val := hh.2 x
    rwa [Nat.min_eq_right ht] at hy

/-- The high argmax is either a tabulated exception or is computed by
    dyadic improvement. The extra field counts the exception dictionary
    lookup cost regardless of which case it returns. -/
def answer (row : Threshold.Row) (keys : Keys) (P : Prefixes)
    (test : Search.Tests) (exception : Work (Option Nat))
    (g b rounds l r : Nat) : Work Nat :=
  let high := match exception.val with
              | some i => (⟨i, 2⟩ : Work Nat)
              | none => Search.climb test b rounds 0
  Work.charge (8 + exception.time + high.time) (merge row keys P g l r high.val)

def ChoiceSpec (f : Nat → Nat) (b rounds : Nat)
    (test : Search.Tests) (exception : Option Nat) : Prop :=
  match exception with
  | some i => i < 2^b ∧ ∀ j < 2^b, f j ≤ f i
  | none => Search.TestSpec test f b rounds

theorem answer_exact {A : List Nat} {keys : Keys} {g b rounds l r : Nat}
    {row : Threshold.Row} {test : Search.Tests} {exception : Work (Option Nat)}
    (hlr : l < r) (hr : r ≤ A.length) (hrnd : A.length < 2^rounds)
    (cov : Covers A keys g b) (hrow : ∀ i < 2^g, row i = Threshold.column (A.drop l) i)
    (index : ChoiceSpec (score (prefixCount A keys) l r) b rounds test exception.val) :
    Exact A l r (answer row keys (prefixCount A keys) test exception g b rounds l r).val := by
  unfold answer
  unfold ChoiceSpec at index
  cases ex : exception.val with
  | some i =>
    rw [ex] at index
    exact merge_correct hlr hr cov hrow index.2
  | none =>
    rw [ex] at index
    have hs : ∀ i < 2^b, score (prefixCount A keys) l r i < 2^rounds := by
      intro i _
      rw [score_count keys (Nat.le_of_lt hlr)]
      exact Nat.lt_of_le_of_lt (Nat.le_trans (slice_count_bound _ _ _) List.count_le_length) hrnd
    exact merge_correct hlr hr cov hrow (Search.climb_max index hs).2

theorem merge_time (row : Threshold.Row) (keys : Keys) (P : Prefixes) (g l r i : Nat) :
    (merge row keys P g l r i).time ≤ g*18 + 24 := by
  have h := Threshold.lookup_time row g (r-l)
  unfold merge
  split <;> dsimp [Work.charge] <;> omega

theorem answer_time (row : Threshold.Row) (keys : Keys) (P : Prefixes)
    (test : Search.Tests) (exception : Work (Option Nat)) (T g b rounds l r : Nat)
    (hT : ∀ p a i, (test p a i).time ≤ T) :
    (answer row keys P test exception g b rounds l r).time ≤
      exception.time + rounds * (20 + T + b*(10+T)) + g*18 + 34 := by
  have h := Search.climb_time hT b rounds 0
  unfold answer
  cases ex : exception.val with
  | some i =>
    have m := merge_time row keys P g l r i
    dsimp [Work.charge]
    omega
  | none =>
    have m := merge_time row keys P g l r (Search.climb test b rounds 0).val
    dsimp [Work.charge]
    omega

end RangeMode
