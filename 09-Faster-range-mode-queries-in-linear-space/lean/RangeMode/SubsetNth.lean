module

public import RangeMode.GateResult
public import RangeMode.ContourSelect

@[expose] public section

namespace RangeMode.Subset
open Probe Packed Thin Digits Deep

/-- The sentinel position of a missing mark is n. -/
def nth (n : Nat) (f : Mask) (j : Nat) := if j < weight n f then whereAt n f j else n

theorem ranked {n : Nat} {f : Mask} {j : Nat} (h : j < weight n f) :
    ∃ i < n, f i = true ∧ weight i f = j := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    by_cases he : j < weight n f
    · obtain ⟨i,hi,hf,hj⟩ := ih he
      exact ⟨i,Nat.lt_succ_of_lt hi,hf,hj⟩
    · change j < weight n f+bit (f n) at h
      have := bit_le (f n)
      refine ⟨n,Nat.lt_succ_self _,?_,by omega⟩
      cases e : f n with
      | true => rfl
      | false => rw [e,show bit false=0 from rfl] at h; omega

theorem nth_correct {n : Nat} {f : Mask} {j : Nat} (hj : j < weight n f) :
    nth n f j < n ∧ f (nth n f j) ∧ weight (nth n f j) f = j := by
  obtain ⟨i,hi,hf,he⟩ := ranked hj
  rw [nth,ite_eq_left hj,← he,whereAt_ok hi hf]
  exact ⟨hi,hf,rfl⟩

theorem nth_at {n i : Nat} {f : Mask} (hi : i < n) (h : f i) :
    nth n f (weight i f) = i := by rw [nth,ite_eq_left (weight_strict hi h),whereAt_ok hi h]

theorem nth_le (n : Nat) (f : Mask) (j : Nat) : nth n f j ≤ n := by
  by_cases hj : j < weight n f
  · exact Nat.le_of_lt (nth_correct hj).1
  · simp [nth,hj]

theorem nth_in {f : Mask} {n j : Nat} (h : nth n f j < n) :
    j < weight n f ∧ f (nth n f j) ∧ weight (nth n f j) f = j := by
  by_cases hj : j < weight n f
  · exact ⟨hj,(nth_correct hj).2⟩
  · simp [nth,hj] at h

theorem nth_mono (n : Nat) (f : Mask) {i j : Nat} (hij : i ≤ j) :
    nth n f i ≤ nth n f j := by
  by_cases hj : j < weight n f
  · have hi := Nat.lt_of_le_of_lt hij hj
    apply Nat.le_of_not_gt; intro h
    have := weight_strict h (nth_correct hj).2.1
    rw [(nth_correct hj).2.2,(nth_correct hi).2.2] at this; omega
  · have h := nth_le n f i
    simpa only [nth,ite_eq_right hj] using h

theorem weight_bound (n : Nat) (f : Mask) : weight n f ≤ n := by
  simpa only [Nat.mul_one] using! total_bound (n := n) (fun i _ => bit_le (f i))

end RangeMode.Subset
