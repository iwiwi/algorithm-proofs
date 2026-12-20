module

public import DynamicLIS.Search

@[expose] public section

/-! Sorted-set facts. All splitting and concatenation semantics in the
    algorithm are on sorted lists with disjoint, value-separated ranges. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace DynamicLIS
variable {α : Type} [LT α] [LE α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
    [DecidableLT α] [DecidableLE α]

def Sep (l r : List α) : Prop := ∀ a ∈ l, ∀ b ∈ r, a < b

theorem sep_append {l r : List α} (h : Sorted (l ++ r)) : Sep l r :=
  (List.pairwise_append.mp h).2.2

theorem Sep.sub {l r a b : List α} (h : Sep l r) (ha : a ⊆ l) (hb : b ⊆ r) :
    Sep a b := fun _ hx _ hy => h _ (ha hx) _ (hb hy)

theorem rank_le_mono {x y : α} (h : x ≤ y) (t : List α) : rank t (.le x) ≤ rank t (.le y) := by
  apply rank_mono
  simp only [Cut.le_test]
  exact fun _ _ h' => Std.le_trans h' h

theorem rank_lt_le (x : α) (t : List α) : rank t (.lt x) ≤ rank t (.le x) := by
  apply rank_mono
  simp only [Cut.le_test,Cut.lt_test]
  exact fun _ _ h => Std.le_of_lt h

theorem rank_le_lt {x y : α} (h : x < y) (t : List α) : rank t (.le x) ≤ rank t (.lt y) := by
  apply rank_mono
  simp only [Cut.le_test,Cut.lt_test]
  exact fun _ _ h' => Std.lt_of_le_of_lt h' h

theorem rank_lt_cons {x : α} {t : List α} (h : Sorted (x::t)) :
    rank t (.lt x) = 0 :=
  rank_zero fun _ ha hb => irref x (lt_trans ((List.pairwise_cons.mp h).1 _ ha)
    ((Cut.lt_test _ _).mp hb))

theorem rank_le_cons {x : α} {t : List α} (h : Sorted (x::t)) :
    rank t (.le x) = 0 :=
  rank_zero fun _ ha hb => irref x (Std.lt_of_lt_of_le ((List.pairwise_cons.mp h).1 _ ha)
    ((Cut.le_test _ _).mp hb))

theorem rank_jump {t : List α} (ht : Sorted t) (x : α) :
    rank t (.le x) ≤ rank t (.lt x) + 1 := by
  induction t with
  | nil => simp
  | cons a t ih =>
    have := ih (List.pairwise_cons.mp ht).2
    by_cases ha : a = x
    · subst a
      rw [rank_cons, rank_le_cons ht]
      split <;> omega
    · simp only [rank_cons,Cut.le_test,Cut.lt_test]
      by_cases h : a ≤ x
      · rw [ite_eq_left h, ite_eq_left (ne_lt h ha)]
        omega
      · rw [ite_eq_right h]
        omega

theorem rank_pos {t : List α} {x : α} (h : x ∈ t) : 0 < rank t (.le x) := by
  obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp h
  simp only [rank_append,rank_cons,Cut.le_test,ite_eq_left (Std.le_refl x)]
  omega

theorem rank_strict {t : List α} {x : α} (h : x ∈ t) :
    rank t (.lt x) < rank t (.le x) := by
  obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp h
  have := rank_lt_le x u
  have := rank_lt_le x v
  simp only [rank_append,rank_cons,Cut.le_test,Cut.lt_test,ite_eq_left (Std.le_refl x),
    ite_eq_right (irref x)]
  omega

theorem zero_of_before {t : List α} {x y : α} (hs : Sorted (x::t)) (h : y < x) :
    rank (x::t) (.le y) = 0 := by
  refine rank_zero fun a ha hp => ?_
  have hx : x ≤ a := by
    rcases List.mem_cons.mp ha with rfl|ha
    · exact Std.le_refl _
    · exact Std.le_of_lt ((List.pairwise_cons.mp hs).1 a ha)
  exact Std.not_lt.mpr (Std.le_trans hx ((Cut.le_test _ _).mp hp)) h

theorem eq_of_ranks {s t : List α} (hs : Sorted s) (ht : Sorted t)
    (h : ∀ y, rank s (.le y) = rank t (.le y)) : s = t := by
  induction s generalizing t with
  | nil =>
    cases t with
    | nil => rfl
    | cons x t =>
      have h₀ := rank_pos (t := x::t) (x := x) (by simp)
      rw [← h] at h₀
      exact absurd h₀ (Nat.lt_irrefl 0)
  | cons x s ih =>
    have hp := rank_pos (t := x::s) (x := x) (by simp)
    cases t with
    | nil =>
      rw [h] at hp
      exact absurd hp (Nat.lt_irrefl 0)
    | cons y t =>
      rcases casesCmp x y with hxy|rfl|hyx
      · rw [h, zero_of_before ht hxy] at hp
        exact absurd hp (Nat.lt_irrefl _)
      · apply congrArg (x :: ·)
        apply ih (List.pairwise_cons.mp hs).2 (List.pairwise_cons.mp ht).2
        intro z
        specialize h z
        simp only [rank_cons] at h
        omega
      · have hq := rank_pos (t := y::t) (x := y) (by simp)
        rw [← h, zero_of_before hs hyx] at hq
        exact absurd hq (Nat.lt_irrefl _)

/-- The last member in a nonempty restriction of any finite alphabet. -/
theorem cut_floor {k : List α} {p : Cut α} (h : ∃ a ∈ k, p.test a = true) :
    ∃ z ∈ k, p.test z = true ∧ ∀ a ∈ k, p.test a → a ≤ z := by
  induction k with
  | nil => simp at h
  | cons x k ih =>
    by_cases he : ∃ a ∈ k, p.test a = true
    · obtain ⟨z,hz,hp,hu⟩ := ih he
      by_cases hx : p.test x = true ∧ z ≤ x
      · refine ⟨x,by simp,hx.1,fun a ha hap => ?_⟩
        rcases List.mem_cons.mp ha with rfl|ha
        · exact Std.le_refl _
        · exact Std.le_trans (hu a ha hap) hx.2
      · refine ⟨z,List.mem_cons_of_mem _ hz,hp,fun a ha hap => ?_⟩
        rcases List.mem_cons.mp ha with rfl|ha
        · exact Std.le_total.resolve_right fun hle => hx ⟨hap,hle⟩
        · exact hu a ha hap
    · obtain ⟨a,ha,hp⟩ := h
      rcases List.mem_cons.mp ha with rfl|ha
      · refine ⟨a,by simp,hp,fun b hb hpb => ?_⟩
        rcases List.mem_cons.mp hb with rfl|hb
        · exact Std.le_refl _
        · exact False.elim (he ⟨b,hb,hpb⟩)
      · exact False.elim (he ⟨a,ha,hp⟩)

theorem rank_floor {s : List α} {p : Cut α} {z : α} (hp : p.test z)
    (hz : ∀ a ∈ s, p.test a → a ≤ z) : rank s p = rank s (.le z) := by
  apply Nat.le_antisymm
  · exact rank_mono s fun a ha h => (Cut.le_test _ _).mpr (hz a ha h)
  · exact rank_mono s fun _ _ h => p.down_le ((Cut.le_test _ _).mp h) hp

theorem rank_witness {s t : List α} {p : Cut α} (h : rank s p < rank t p) :
    ∃ z ∈ t, p.test z ∧ rank s (.le z) < rank t (.le z) := by
  have hex : ∃ z ∈ t, p.test z = true := by
    apply Classical.byContradiction
    intro hn
    have hz : rank t p = 0 := rank_zero fun a ha hp => hn ⟨a,ha,hp⟩
    omega
  obtain ⟨z,hz,hp,hu⟩ := cut_floor hex
  have hs : rank s (.le z) ≤ rank s p :=
    rank_mono s fun _ _ ht => p.down_le ((Cut.le_test _ _).mp ht) hp
  exact ⟨z,hz,hp,by rw [← rank_floor hp hu]; omega⟩

/-- Rejoin disjoint halves at a key. -/
def splice (a b : List α) (c : Option α) :=
  match c with
  | none => a
  | some x => a.filter (Cut.lt x).test ++ above (.lt x) b

theorem splice_sorted {a b : List α} (ha : Sorted a) (hb : Sorted b) (c : Option α) :
    Sorted (splice a b c) := by
  cases c with
  | none => exact ha
  | some x =>
    refine List.pairwise_append.mpr ⟨ha.filter _,hb.filter _,?_⟩
    intro i hi j hj
    have h₁ := (Cut.lt_test _ _).mp (List.mem_filter.mp hi).2
    have h₂ := (mem_above.mp hj).2
    exact Std.lt_of_lt_of_le h₁ (Std.not_lt.mp fun h => h₂ ((Cut.lt_test _ _).mpr h))

theorem splice_mem {a b : List α} {c : Option α} {z : α} (h : z ∈ splice a b c) :
    z ∈ a ∨ z ∈ b := by
  cases c with
  | none => exact .inl h
  | some x =>
    exact (List.mem_append.mp h).imp (fun ha => (List.mem_filter.mp ha).1)
      (fun hb => (mem_above.mp hb).1)

theorem splice_before (a b : List α) {x y : α} (h : y < x) :
    rank (splice a b (some x)) (.le y) = rank a (.le y) := by
  have hn : rank (above (.lt x) b) (.le y) = 0 := by
    refine rank_zero fun z hz hp => ?_
    exact (mem_above.mp hz).2 ((Cut.lt_test _ _).mpr
      (Std.lt_of_le_of_lt ((Cut.le_test _ _).mp hp) h))
  simp only [splice,rank_append,hn,Nat.add_zero]
  unfold rank
  rw [List.filter_filter]
  apply congrArg List.length
  apply List.filter_congr
  intro z _
  by_cases hy : (Cut.le y).test z = true
  · have ht := (Cut.lt_test _ _).mpr (Std.lt_of_le_of_lt ((Cut.le_test _ _).mp hy) h)
    rw [hy,ht]
    rfl
  · simp [Bool.eq_false_iff.mpr hy]

theorem splice_after (a b : List α) {x y : α} (h : x ≤ y)
    (hc : rank a (.lt x) = rank b (.lt x)) :
    rank (splice a b (some x)) (.le y) = rank b (.le y) := by
  have hie : ∀ z, (Cut.lt x).test z → (Cut.le y).test z := by
    simp only [Cut.lt_test,Cut.le_test]
    exact fun _ hz => Std.le_trans (Std.le_of_lt hz) h
  have hr : rank (a.filter (Cut.lt x).test) (.le y) = rank a (.lt x) :=
    rank_of_all fun z hz => hie z (List.mem_filter.mp hz).2
  rw [splice,rank_append,hr,hc,← rank_gap hie]

end DynamicLIS
