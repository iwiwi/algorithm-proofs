module

public import DynamicLIS.Tails

@[expose] public section

/-! Correctness of patience ranks under arbitrary upper cuts. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace DynamicLIS
variable {α : Type} [LT α] [LE α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
    [DecidableLT α] [DecidableLE α]

structure Chain (w : List α) (p : Cut α) (z : List α) : Prop where
  sub : z.Sublist w
  inc : Sorted z
  cap : ∀ x ∈ z, p.test x = true

def Best (w : List α) (p : Cut α) (n : Nat) : Prop :=
  (∃ z, Chain w p z ∧ z.length = n) ∧ ∀ z, Chain w p z → z.length ≤ n

theorem Best.unique {w : List α} {p : Cut α} {n m : Nat} (a : Best w p n)
    (b : Best w p m) : n = m := by
  obtain ⟨s,hs,rfl⟩ := a.1
  obtain ⟨t,ht,rfl⟩ := b.1
  exact Nat.le_antisymm (b.2 _ hs) (a.2 _ ht)

theorem Chain.extend {w z : List α} {p : Cut α} {x : α}
    (h : Chain w (.lt x) z) (hx : p.test x) : Chain (w ++ [x]) p (z ++ [x]) := by
  refine ⟨h.sub.append_right _, List.pairwise_append.mpr
    ⟨h.inc, by simp, ?_⟩, ?_⟩
  · intro a ha y hy
    have := List.mem_singleton.mp hy
    subst y
    exact (Cut.lt_test _ _).mp (h.cap a ha)
  · intro a ha
    rcases List.mem_append.mp ha with ha|ha
    · exact p.down ((Cut.lt_test _ _).mp (h.cap a ha)) hx
    · exact (List.mem_singleton.mp ha) ▸ hx

theorem Chain.weaken {w z : List α} {p : Cut α} (h : Chain w p z) (v : List α) :
    Chain (w ++ v) p z :=
  ⟨h.sub.trans (List.sublist_append_left _ _), h.inc, h.cap⟩

theorem Chain.casesLast {w z : List α} {p : Cut α} {x : α}
    (h : Chain (w ++ [x]) p z) :
    Chain w p z ∨ (p.test x ∧ ∃ s, z = s ++ [x] ∧ Chain w (.lt x) s) := by
  obtain ⟨s,t,rfl,hs,ht⟩ := List.sublist_append_iff.mp h.sub
  have ht' : t = [] ∨ t = [x] := by
    rcases List.sublist_cons_iff.mp ht with ht|⟨r,rfl,hr⟩
    · exact .inl (by simpa using ht)
    · have hr' : r = [] := by simpa using hr
      exact .inr (by rw [hr'])
  rcases ht' with rfl|rfl
  · rw [List.append_nil] at h ⊢
    exact .inl ⟨hs, h.inc, h.cap⟩
  · obtain ⟨hi,_,hlt⟩ := List.pairwise_append.mp h.inc
    refine .inr ⟨h.cap x (by simp), s, rfl, hs, hi, ?_⟩
    exact fun y hy => (Cut.lt_test _ _).mpr (hlt y hy x (by simp))

theorem best_push {w t : List α} (ht : Sorted t)
    (inv : ∀ p, Best w p (rank t p)) (x : α) (p : Cut α) :
    Best (w ++ [x]) p (rank (push t x) p) := by
  rw [rank_push ht]
  obtain ⟨a,ha,la⟩ := (inv p).1
  obtain ⟨b,hb,lb⟩ := (inv (.lt x)).1
  constructor
  · by_cases hx : p.test x = true
    · rw [ite_eq_left hx]
      by_cases he : rank t (.lt x) + 1 ≤ rank t p
      · exact ⟨a,ha.weaken _, by omega⟩
      · exact ⟨b ++ [x], hb.extend hx, by simp; omega⟩
    · exact ⟨a,ha.weaken _, by rw [ite_eq_right hx, la]⟩
  · intro z hz
    rcases hz.casesLast with hz|⟨hx,s,rfl,hs⟩
    · have := (inv p).2 _ hz
      split <;> omega
    · have := (inv (.lt x)).2 _ hs
      rw [ite_eq_left hx, List.length_append, List.length_singleton]
      omega

theorem best_run {w t : List α} (ht : Sorted t)
    (inv : ∀ p, Best w p (rank t p)) (v : List α) (p : Cut α) :
    Best (w ++ v) p (rank (run t v) p) := by
  induction v generalizing w t with
  | nil => simpa using inv p
  | cons a v ih =>
    simpa using ih (push_sorted a ht) (best_push ht inv a)

theorem best_sorted {t : List α} (ht : Sorted t) (p : Cut α) : Best t p (rank t p) := by
  constructor
  · exact ⟨_, ⟨List.filter_sublist, ht.filter p.test,
      fun _ hx => (List.mem_filter.mp hx).2⟩, rfl⟩
  · intro z hz
    have hsub := hz.sub.filter p.test
    rw [List.filter_eq_self.mpr hz.cap] at hsub
    exact hsub.length_le

theorem best_tails (w : List α) (p : Cut α) : Best w p (rank (tails w) p) := by
  simpa [tails] using best_run (t := ([] : List α)) .nil (best_sorted .nil) w p

theorem exact_tails (w : List α) : Exact w (tails w).length := by
  have hs := best_tails w .all
  rw [rank_all] at hs
  obtain ⟨z,hz,h⟩ := hs.1
  exact ⟨⟨z,hz.sub,hz.inc,h⟩, fun _ he hi => hs.2 _ ⟨he,hi,fun _ _ => rfl⟩⟩

theorem run_best {t : List α} (ht : Sorted t) (w : List α) (p : Cut α) :
    Best (t ++ w) p (rank (run t w) p) :=
  best_run ht (best_sorted ht) w p

theorem run_bound {t : List α} (ht : Sorted t) (w : List α) :
    (run t w).length ≤ t.length + w.length := by
  obtain ⟨z,hz,l⟩ := (run_best ht w .all).1
  have := hz.sub.length_le
  simp at l this
  omega

theorem tails_bound (w : List α) : (tails w).length ≤ w.length := by
  simpa [tails] using run_bound (t := ([] : List α)) .nil w

end DynamicLIS
