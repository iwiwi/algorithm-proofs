module

public import DynamicLIS.Inclusion

@[expose] public section

/-!
When small letters are ignored, more large pile tops can survive.
This gives the quadrangle inequality needed for both kinds of merge,
without a geometric path-intersection axiom.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace DynamicLIS
variable {α : Type} [LT α] [LE α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
    [DecidableLT α] [DecidableLE α]

/-- Remove a down-set of keys. -/
def above (p : Cut α) (w : List α) := w.filter (fun x => !(p.test x))

@[simp] theorem mem_above {x : α} {p : Cut α} {w : List α} :
    x ∈ above p w ↔ x ∈ w ∧ ¬p.test x = true := by simp [above]

@[simp] theorem above_append (p : Cut α) (a b : List α) :
    above p (a ++ b) = above p a ++ above p b := List.filter_append _ _

theorem above_cons (p : Cut α) (x : α) (t : List α) :
    above p (x :: t) = if p.test x then above p t else x :: above p t := by
  cases h : p.test x <;> simp [above,h]

theorem push_low (p : Cut α) (t : List α) {x : α} (hx : p.test x) :
    (above p (push t x)).Sublist (above p t) := by
  induction t with
  | nil => simp [push,hx,above]
  | cons a t ih =>
    rw [push]
    split
    · rename_i ha
      simpa only [above_cons, p.down ha hx, ite_true] using ih
    · rw [above_cons,ite_eq_left hx,above_cons]
      split
      · exact .refl _
      · exact List.sublist_cons_self _ _

theorem push_high (p : Cut α) {t : List α} (ht : Sorted t) {x : α} (hx : ¬p.test x = true) :
    above p (push t x) = push (above p t) x := by
  induction t with
  | nil => simp [push,hx,above]
  | cons a t ih =>
    obtain ⟨ha,ht⟩ := List.pairwise_cons.mp ht
    rw [push]
    split
    · rename_i h
      rw [above_cons,above_cons,ih ht]
      split
      · rfl
      · rw [push,ite_eq_left h]
    · rename_i h
      have hp : ¬p.test a = true := fun hh => hx (p.down_le (Std.not_lt.mp h) hh)
      rw [above_cons, ite_eq_right hx, above_cons, ite_eq_right hp, push, ite_eq_right h]

theorem high_sub (p : Cut α) {s t : List α} (hs : Sorted s) (ht : Sorted t)
    (h : (above p s).Sublist t) (w : List α) :
    (above p (run s w)).Sublist (run t (above p w)) := by
  induction w generalizing s t with
  | nil => exact h
  | cons x w ih =>
    rw [run_cons, above_cons]
    split
    · rename_i hx
      exact ih (push_sorted _ hs) ht ((push_low p _ hx).trans h)
    · rename_i hx
      rw [run_cons]
      apply ih (push_sorted _ hs) (push_sorted _ ht)
      rw [push_high p hs hx]
      exact push_sub h ht _

theorem high_tails_sub (p : Cut α) (w : List α) :
    (above p (tails w)).Sublist (tails (above p w)) :=
  high_sub p .nil .nil (.refl []) w

theorem above_above {p q : Cut α} (h : ∀ x, p.test x → q.test x) (w : List α) :
    above q (above p w) = above q w := by
  unfold above
  rw [List.filter_filter]
  apply List.filter_congr
  intro x hx
  have := h x
  cases hp : p.test x <;> cases hq : q.test x <;> simp_all

theorem rank_gap {p q : Cut α} (h : ∀ x, p.test x → q.test x) (w : List α) :
    rank w q = rank w p + rank (above p w) q := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    simp only [rank_cons,above_cons]
    by_cases hp : p.test x = true
    · simp only [hp,h x hp,ite_true]
      omega
    · simp only [ite_eq_right hp,rank_cons]
      omega

theorem rank_sub {s t : List α} (h : s.Sublist t) (p : Cut α) : rank s p ≤ rank t p :=
  (h.filter p.test).length_le

theorem increment_le {s t : List α} {p q : Cut α}
    (hsub : (above p s).Sublist (above p t)) (h : ∀ x, p.test x → q.test x) :
    rank s q + rank t p ≤ rank s p + rank t q := by
  have := rank_sub hsub q
  have := rank_gap h s
  have := rank_gap h t
  omega

def profile (w : List α) (p : Cut α) := tails (above p w)

theorem profile_high {a b p : Cut α}
    (hab : ∀ x, a.test x → b.test x) (hbp : ∀ x, b.test x → p.test x)
    (u w : List α) :
    (above p (profile w a)).Sublist (above p (profile (u ++ w) b)) := by
  have h := high_tails_sub b (above a w)
  rw [above_above hab] at h
  have k := h.trans (suffix_tails_sub (above b u) (above b w))
  have k' : (above p (above b (profile w a))).Sublist (above p (profile (u ++ w) b)) := by
    simp only [profile,above_append]
    exact k.filter _
  rwa [above_above hbp] at k'

/-- Quadrangle inequality for lower cuts a ≤ b and upper cuts p ≤ q.
    The row with higher floor b may even have extra letters on the left. -/
theorem anti_monge {a b p q : Cut α} (hab : ∀ x, a.test x → b.test x)
    (hbp : ∀ x, b.test x → p.test x) (hpq : ∀ x, p.test x → q.test x)
    (u w : List α) :
    rank (profile w a) q + rank (profile (u ++ w) b) p ≤
      rank (profile w a) p + rank (profile (u ++ w) b) q :=
  increment_le (profile_high hab hbp u w) hpq

/-- One static row, indexed by its least allowed key. -/
def row (w : List α) (x : α) := profile w (.lt x)

theorem row_monge {x y a b : α} (hxy : x < y) (hya : y ≤ a) (hab : a ≤ b) (w : List α) :
    rank (row w x) (.le b) + rank (row w y) (.le a) ≤
      rank (row w x) (.le a) + rank (row w y) (.le b) := by
  have h₁ : ∀ t, (Cut.lt x).test t → (Cut.lt y).test t := by
    simp only [Cut.lt_test]
    exact fun t h => lt_trans h hxy
  have h₂ : ∀ t, (Cut.lt y).test t → (Cut.le a).test t := by
    simp only [Cut.lt_test,Cut.le_test]
    exact fun t h => Std.le_trans (Std.le_of_lt h) hya
  have h₃ : ∀ t, (Cut.le a).test t → (Cut.le b).test t := by
    simp only [Cut.le_test]
    exact fun t h => Std.le_trans h hab
  simpa [row] using anti_monge h₁ h₂ h₃ [] w

end DynamicLIS
