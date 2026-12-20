module

public import DynamicLIS.Detect

@[expose] public section

/-! Row sharing for the compact implementation. All copies of one value
    are excluded at once. Adjacent profiles can still differ by at most
    one deletion after the new minimum is installed. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace DynamicLIS
variable {α : Type} [LT α] [LE α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
    [DecidableLT α] [DecidableLE α]

theorem tails_length_sub {u w : List α} (h : u.Sublist w) :
    (tails u).length ≤ (tails w).length := by
  obtain ⟨z,hz,hi,hl⟩ := (exact_tails u).1
  rw [← hl]
  exact (exact_tails w).2 z (hz.trans h) hi

theorem row_head {x : α} {w : List α} (hx : x ∈ w) :
    ∃ v, row w x = x::v := by
  have hp := score_pos hx (Std.le_refl x) []
  simp only [score,ite_eq_left (Std.le_refl x),rank_nil,Nat.zero_add] at hp
  have hs : Sorted (row w x) := tails_sorted _
  cases h : row w x with
  | nil => rw [h] at hp; exact absurd hp (Nat.lt_irrefl _)
  | cons z v =>
    have hm : z ∈ row w x := by simp [h]
    have h₁ := (profile_mem hm).2
    have h₂ : x ≤ z := Std.not_lt.mp fun hh => h₁ ((Cut.lt_test _ _).mpr hh)
    rw [h] at hp hs
    refine ⟨v,?_⟩
    rcases casesLE z x with he|he
    · rw [Std.le_antisymm he h₂]
    · rw [zero_of_before hs he] at hp
      omega

theorem row_compact {w : List α} {x : α} (hx : x ∈ w) :
    ∃ v, row w x = x::v ∧ Near v (profile w (.le x)) := by
  obtain ⟨v,hv⟩ := row_head hx
  have hs : Sorted (row w x) := tails_sorted _
  rw [hv] at hs
  have hgt := (List.pairwise_cons.mp hs).1
  have hab : ∀ a, (Cut.lt x).test a → (Cut.le x).test a := by
    simp only [Cut.lt_test,Cut.le_test]
    exact fun _ h => Std.le_of_lt h
  have hs' := high_tails_sub (.le x) (above (.lt x) w)
  rw [above_above hab] at hs'
  have hh : above (.le x) (row w x) = v := by
    rw [hv,above_cons,ite_eq_left ((Cut.le_test _ _).mpr (Std.le_refl _))]
    apply List.filter_eq_self.mpr
    intro z hz
    have hn := ((Std.LawfulOrderLT.lt_iff _ _).mp (hgt z hz)).2
    simp [Bool.eq_false_iff,hn]
  have hsub : (above (.le x) w).Sublist (above (.lt x) w) := by
    rw [← above_above hab w]
    exact List.filter_sublist
  have hl : (profile w (.le x)).length ≤ (row w x).length := tails_length_sub hsub
  rw [hv,List.length_cons] at hl
  refine ⟨v,hv,?_,hl⟩
  rw [←hh]
  exact hs'

theorem row_adjacent {w : List α} {x y : α} (hx : x ∈ w) (hxy : x < y)
    (gap : ∀ a ∈ w, x < a → y ≤ a) :
    Near (row w x) (x :: row w y) := by
  have he : profile w (.le x) = row w y := by
    unfold row profile above
    apply congrArg tails
    apply List.filter_congr
    intro z hz
    by_cases hzx : z ≤ x
    · have hzy := Std.lt_of_le_of_lt hzx hxy
      rw [(Cut.le_test _ _).mpr hzx,(Cut.lt_test _ _).mpr hzy]
    · have hxz := (casesLE z x).resolve_left hzx
      have hzy := Std.not_lt.mpr (gap z hz hxz)
      simp [Cut.le,Cut.lt,hzx,hzy]
  obtain ⟨v,hv,hn⟩ := row_compact hx
  rw [he] at hn
  rw [hv]
  exact ⟨hn.sub.cons_cons _, Nat.succ_le_succ hn.small⟩

/-- Discard a temporary extracted row after translating its one-key
    difference to a persistent update on the previous row. -/
theorem rebuild_shared {w : List α} {x : α} {h : Nat}
    (hx : x ∈ w) (hl : w.length + 1 < 2^h) :
    let extended := x :: profile w (.le x)
    let raw := row w x
    toggle extended (locate h extended raw).val = raw := by
  obtain ⟨v,hv,hn⟩ := row_compact hx
  have hc : Close (x :: profile w (.le x)) (row w x) := by
    rw [hv]
    exact .inr ⟨hn.sub.cons_cons _,Nat.succ_le_succ hn.small⟩
  have hb (p : Cut α) : (profile w p).length ≤ w.length :=
    Nat.le_trans (tails_bound _) (List.length_filter_le _ _)
  have he : Fits h (x :: profile w (.le x)) :=
    ⟨start_sorted _ _,Nat.lt_of_le_of_lt (Nat.succ_le_succ (hb _)) hl⟩
  have hr : Fits h (row w x) := ⟨tails_sorted _,Nat.lt_of_le_of_lt (hb _) (by omega)⟩
  exact (locate_ok he hr hc).apply he.sorted hr.sorted

end DynamicLIS
