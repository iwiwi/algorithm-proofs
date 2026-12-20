module

public import DynamicLIS.Optimal

@[expose] public section

/-! A comparable pair of input sets remains comparable under an
    arbitrary common word. One extra input key produces at most one
    extra output key. No assumption on the positions of equal letters. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace DynamicLIS
variable {α : Type} [LT α] [LE α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
    [DecidableLT α] [DecidableLE α]

theorem push_of_ge {t : List α} {x : α} (h : ∀ a ∈ t, x ≤ a) :
    push t x = x :: t.tail := by
  cases t with
  | nil => rfl
  | cons a t => simp [push, Std.not_lt.mpr (h a (by simp))]

theorem push_append {t : List α} {x : α} (h : ∀ a ∈ t, a < x) :
    push t x = t ++ [x] := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp [push,h.1,ih h.2]

theorem push_lengths (t : List α) (x : α) :
    (push t x).length = t.length ∨
    ((push t x).length = t.length + 1 ∧ ∀ a ∈ t, a < x) := by
  induction t with
  | nil => simp [push]
  | cons a t ih =>
    rw [push]
    split
    · rename_i ha
      simp only [List.length_cons,List.mem_cons,forall_eq_or_imp]
      rcases ih with ih|⟨l,h⟩
      · exact .inl (by omega)
      · exact .inr ⟨by omega,ha,h⟩
    · exact .inl rfl

theorem push_sub {s t : List α} (h : s.Sublist t) (ht : Sorted t) (x : α) :
    (push s x).Sublist (push t x) := by
  induction h with
  | slnil => exact .refl _
  | @cons s t a h ih =>
    obtain ⟨ha,ht'⟩ := List.pairwise_cons.mp ht
    rw [push]
    split
    · exact (ih ht').cons _
    · rename_i hn
      have hx : ∀ y ∈ s, x ≤ y := fun y hy =>
        Std.le_trans (Std.not_lt.mp hn) (Std.le_of_lt (ha y (h.subset hy)))
      rw [push_of_ge hx]
      have htail : s.tail.Sublist s := by
        cases s with
        | nil => exact .refl _
        | cons a s => exact List.sublist_cons_self _ _
      exact (htail.trans h).cons_cons _
  | @cons_cons s t a h ih =>
    rw [push, push]
    split
    · exact (ih (List.pairwise_cons.mp ht).2).cons_cons _
    · exact h.cons_cons _

theorem run_sub {s t : List α} (h : s.Sublist t) (ht : Sorted t) (w : List α) :
    (run s w).Sublist (run t w) := by
  induction w generalizing s t with
  | nil => exact h
  | cons x v ih => exact ih (push_sub h ht x) (push_sorted x ht)

theorem suffix_tails_sub (u v : List α) :
    (tails v).Sublist (tails (u ++ v)) := by
  simp only [tails,run_append]
  exact run_sub (List.nil_sublist _) (tails_sorted _) v

/-- A one-element extension, or equality. -/
structure Near (s t : List α) : Prop where
  sub : s.Sublist t
  small : t.length ≤ s.length + 1

theorem Near.refl (t : List α) : Near t t := ⟨.refl _, Nat.le_succ _⟩

theorem Near.push {s t : List α} (h : Near s t) (ht : Sorted t) (x : α) :
    Near (DynamicLIS.push s x) (DynamicLIS.push t x) := by
  refine ⟨push_sub h.sub ht x, ?_⟩
  have hl := h.small
  rcases push_lengths t x with h₁|⟨h₁,hx⟩
  · rcases push_lengths s x with h₂|⟨h₂,_⟩ <;> omega
  · rw [push_append (t := s) (x := x) fun a ha => hx a (h.sub.subset ha)]
    simp only [List.length_append, List.length_singleton]
    omega

theorem Near.run {s t : List α} (h : Near s t) (ht : Sorted t) (w : List α) :
    Near (DynamicLIS.run s w) (DynamicLIS.run t w) := by
  induction w generalizing s t with
  | nil => exact h
  | cons x w ih => exact ih (h.push ht x) (push_sorted x ht)

/-- The shared smaller set at the edited position. -/
def trim : List α → α → List α
  | [], _ => []
  | a::t, x => if a < x then a :: trim t x else t

theorem trim_near (t : List α) (x : α) :
    Near (trim t x) t ∧ Near (trim t x) (push t x) := by
  induction t with
  | nil => exact ⟨Near.refl _, List.nil_sublist _, Nat.le_refl _⟩
  | cons a t ih =>
    rw [trim,push]
    split
    · obtain ⟨⟨h,l⟩,⟨k,m⟩⟩ := ih
      exact ⟨⟨h.cons_cons _, Nat.succ_le_succ l⟩, k.cons_cons _, Nat.succ_le_succ m⟩
    · exact ⟨⟨List.sublist_cons_self _ _,Nat.le_refl _⟩,
        List.sublist_cons_self _ _, Nat.le_refl _⟩

theorem one_edit {t : List α} (ht : Sorted t) (u v : List α) (x : α) :
    let c := run (trim (run t u) x) v
    Near c (run t (u ++ v)) ∧ Near c (run t (u ++ x::v)) := by
  simp only [run_append,run_cons]
  obtain ⟨a,b⟩ := trim_near (run t u) x
  exact ⟨a.run (run_sorted ht _) v, b.run (push_sorted _ (run_sorted ht _)) v⟩

def Extra (s t : List α) (x : α) : Prop :=
  ∃ a b, s = a ++ b ∧ t = a ++ x::b

theorem Near.cases {s t : List α} (h : Near s t) : s = t ∨ ∃ x, Extra s t x := by
  obtain ⟨h,hl⟩ := h
  induction h with
  | slnil => exact .inl rfl
  | @cons s t a h ih =>
    have he : s.length = t.length := by
      have := h.length_le
      simp only [List.length_cons] at hl
      omega
    exact .inr ⟨a,[],t,h.eq_of_length he,rfl⟩
  | @cons_cons s t a h ih =>
    simp only [List.length_cons] at hl
    rcases ih (by omega) with rfl|⟨x,u,v,rfl,rfl⟩
    · exact .inl rfl
    · exact .inr ⟨x,a::u,v,rfl,rfl⟩

theorem Extra.mem {s t : List α} {x : α} (h : Extra s t x) : x ∈ t := by
  obtain ⟨_,_,_,rfl⟩ := h
  simp

theorem Extra.rank {s t : List α} {x : α} (h : Extra s t x) (p : Cut α) :
    DynamicLIS.rank t p = DynamicLIS.rank s p + if p.test x then 1 else 0 := by
  obtain ⟨u,v,rfl,rfl⟩ := h
  simp only [rank_append,rank_cons]
  omega

theorem Extra.changed {s t : List α} {x y : α} (h : Extra s t x) :
    DynamicLIS.rank s (.le y) ≠ DynamicLIS.rank t (.le y) ↔ x ≤ y := by
  simp only [h.rank, Cut.le_test]
  split <;> simp_all

end DynamicLIS
