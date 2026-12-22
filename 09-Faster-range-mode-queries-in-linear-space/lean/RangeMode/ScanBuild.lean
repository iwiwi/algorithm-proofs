module

public import RangeMode.LinearFields

@[expose] public section

/-! Two preprocessing invariants. The stable scatter writes exactly the
specified end boundaries. One growing histogram generates an entire row
of capped optima. These support the loop budgets in Baseline.lean. -/
namespace RangeMode.Positions

def cell (A : List Nat) (i : Nat) := base A (key A i)+ord A i

theorem scatter {A : List Nat} {i : Nat} (hi : i < A.length) :
    cell A i < A.length ∧ endAt A (cell A i) = i+1 := by
  have h := ord_lt hi
  have ht := fits A (key A i)
  unfold cell
  rw [endAt_eq h]
  have hp := step hi (key A i)
  rw [ite_eq_left rfl] at hp
  have h1 := (Threshold.reach_spec (Nat.le_of_lt hi) (x := key A i) (f := ord A i+1))
  have h2 := (Threshold.reach_spec (show i+1 ≤ A.length from hi) (x := key A i) (f := ord A i+1))
  unfold ord at *
  omega

theorem base_succ (A : List Nat) (x : Nat) : base A (x+1) = base A x + A.count x := by
  induction A with
  | nil => simp [base]
  | cons a A ih =>
    unfold base at *
    simp only [List.countP_cons,List.count_cons,decide_eq_true_eq,beq_iff_eq]
    split <;> split <;> split <;> omega

theorem base_end (A : List Nat) (m : Nat) (h : ∀ a ∈ A, a < m) :
    base A m = A.length := by
  induction A with
  | nil => simp [base]
  | cons a A ih =>
    have ha := h a List.mem_cons_self
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    unfold base at *
    simp [ha,ht]

theorem owns_some (A : List Nat) (m j : Nat) (h : j < base A m) :
    ∃ x, base A x ≤ j ∧ j < base A x + A.count x := by
  induction m with
  | zero => simp [base] at h
  | succ m ih =>
    by_cases ht : j < base A m
    · exact ih ht
    · rw [base_succ] at h
      exact ⟨m,by omega,h⟩

theorem scatter_full {A : List Nat} {M j : Nat} (keys : ∀ x ∈ A, x < M) (hj : j < A.length) :
    ∃ i, i < A.length ∧ cell A i = j := by
  obtain ⟨x,hx,hx'⟩ := owns_some A M j (by rwa [base_end A M keys])
  have h1 : (A.take 0).count x < j-base A x+1 := by simp
  have h2 : j-base A x+1 ≤ (A.take A.length).count x := by rw [List.take_length]; omega
  obtain ⟨i,_,hi,he,hk,_⟩ := Fringe.crossing (Nat.le_refl _) (Nat.zero_le _) h1 h2
  refine ⟨i,hi,?_⟩
  rw [cell,ord,he]
  omega

end RangeMode.Positions

namespace RangeMode.Fringe
open Positions

theorem freq_step {A : List Nat} {l r : Nat} (hl : l ≤ r) (hr : r < A.length) (x : Nat) :
    freq A l (r+1) x = freq A l r x + if key A r = x then 1 else 0 := by
  have h1 := count_diff A x hl
  have h2 := count_diff A x (show l ≤ r+1 by omega)
  have h3 := step hr x
  unfold freq
  omega

theorem peak_step {A : List Nat} {l r : Nat} (hl : l ≤ r) (hr : r < A.length) :
    peak A l (r+1) = max (peak A l r) (freq A l r (key A r)+1) := by
  have hp := peak_mono A l (show r ≤ r+1 by omega)
  have hx := upper A l (r+1) (key A r)
  rw [freq_step hl hr,ite_eq_left rfl] at hx
  let y := topKey A l (r+1)
  have hu := upper A l r y
  have he : peak A l (r+1) = freq A l r y + if key A r = y then 1 else 0 := freq_step hl hr y
  split at he
  · rename_i e
    rw [← e] at he
    omega
  · omega

theorem freq_clipped {A : List Nat} {l r : Nat} (hl : l ≤ r) (hr : A.length ≤ r) (x : Nat) :
    freq A l (r+1) x = freq A l r x := by
  have h1 := count_diff A x hl
  have h2 := count_diff A x (show l ≤ r+1 by omega)
  rw [List.take_of_length_le hr] at h1
  rw [List.take_of_length_le (Nat.le_trans hr (Nat.le_succ _))] at h2
  unfold freq
  omega

theorem peak_clipped {A : List Nat} {l r : Nat} (hl : l ≤ r) (hr : A.length ≤ r) :
    peak A l (r+1) = peak A l r := by
  apply Nat.le_antisymm _ (peak_mono A l (Nat.le_succ _))
  change freq A l (r+1) (topKey A l (r+1)) ≤ _
  rw [freq_clipped hl hr]
  exact upper _ _ _ _

end RangeMode.Fringe
