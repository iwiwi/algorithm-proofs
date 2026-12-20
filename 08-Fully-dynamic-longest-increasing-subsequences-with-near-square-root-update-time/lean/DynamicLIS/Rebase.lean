module

public import DynamicLIS.Normal

@[expose] public section

/-! Shifting the right group to the baseline of the left group.
H charges one external set rank. All count-tree operations are charged
one unit per visited node (including path copies). -/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace DynamicLIS
namespace Jumps
variable {α β : Type} [LT α] [LE α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
    [DecidableLT α] [DecidableLE α]

def gap (t : List α) (x z : α) := rank t (.lt z) - rank t (.lt x)

def rebase (H : Nat) (s : Tree α β) (t : List α) (a b : Counts) :
    Option α → Option α → Paid Counts
  | none,_ => .unit b
  | _,none => .unit a
  | some x,some z =>
    let c := bump z (gap t x z) s b
    let d := combine a c.val 0
    ⟨d.val,2*H+c.work+d.work+1⟩

theorem gap_rank {x z : α} (h : x < z) (t : List α) :
    rank t (.lt x) + gap t x z = rank t (.lt z) := by
  have := Nat.le_trans (rank_lt_le x t) (rank_le_lt h t)
  unfold gap
  omega

theorem compare_after {s : Tree α β} {w t r : List α} {x z : α} {a b : Counts} {c : Paid Counts}
    (hxz : x < z) (hr : Normal s w t (z::r) b)
    (hc : Bumped z (gap t x z) s b c) (y : α) :
    (atKey s a y < atKey s c.val y ↔
       offset t y (some x) + atKey s a y < offset t y (some z) + atKey s b y) ∧
    offset t y (some x) + max (atKey s a y) (atKey s c.val y) =
       max (offset t y (some x) + atKey s a y) (offset t y (some z) + atKey s b y) := by
  have he := hc.scores y
  simp only [offset,he]
  by_cases hz : z ≤ y
  · have := gap_rank hxz t
    rw [ite_eq_left hz,ite_eq_left hz,ite_eq_left (Std.le_trans (Std.le_of_lt hxz) hz)]
    omega
  · simp only [ite_eq_right hz,hr.before hz]
    omega

def rebaseRate (H d : Nat) := 2*H + 2*d + 3

theorem rebase_ok {s : Tree α β} {w t l r : List α} {a b : Counts} (H : Nat)
    (hl : Normal s w t l a) (hr : Normal s w t r b) (hs : Sep l r) (hk : w ⊆ s.keys) :
    let v := rebase H s t a b l.head? r.head?
    Normal s w t (l ++ r) v.val ∧ v.work ≤ rebaseRate H s.depth := by
  cases l with
  | nil => simp only [List.head?_nil,rebase,List.nil_append,Paid.unit]
           exact ⟨hr,by simp [rebaseRate]⟩
  | cons x l =>
    cases r with
    | nil =>
      rw [List.append_nil]
      exact ⟨hl,by simp [rebase,Paid.unit,rebaseRate]⟩
    | cons z r =>
      have hxz := hs x (by simp) z (by simp)
      have h₁ := bump_ok (gap t x z) hr.align (hk (hr.sub (by simp : z ∈ z::r)))
      have h₂ := compare_after (a := a) hxz hr h₁
      have h₃ : Cross s a (bump z (gap t x z) s b).val 0 := by
        intro u v huv
        simp only [Nat.zero_add,(h₂ u).1,(h₂ v).1]
        exact maximum_rising hs huv (hl.atMax u) (hr.atMax u) (hl.atMax v) (hr.atMax v)
      have hm := combine_ok hl.align h₁.align h₃
      simp only [List.head?_cons,rebase]
      refine ⟨⟨hm.align,List.append_subset.mpr ⟨hl.sub,hr.sub⟩,
        List.pairwise_append.mpr ⟨hl.sorted,hr.sorted,hs⟩,?_⟩,?_⟩
      · intro y
        have hmax := (hl.atMax y).append (hr.atMax y)
        have he := hm.scores y
        simp only [Nat.zero_add] at he
        simp only [List.cons_append,List.head?_cons,he,(h₂ y).2]
        exact hmax
      · have := h₁.work
        have := hm.work
        unfold rebaseRate
        omega

end Jumps
end DynamicLIS
