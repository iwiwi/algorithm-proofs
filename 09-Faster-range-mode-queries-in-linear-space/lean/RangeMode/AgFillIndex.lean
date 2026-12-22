module

public import RangeMode.AgSaltGame

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Sift (Format Acc)

def completeChunks (p : Format) (n : Nat) (xs : List Nat) := min n (xs.length/p.a)

theorem chunks_zero (p : Format) (n : Nat) {xs : List Nat} (h : xs.length<p.a) :
    completeChunks p n xs=0 := by simp [completeChunks,Nat.div_eq_of_lt h]

theorem chunks_succ (p : Format) (n : Nat) {xs : List Nat} (h : p.a≤xs.length) :
    completeChunks p (n+1) xs=completeChunks p n (xs.drop p.a)+1 := by
  unfold completeChunks
  have ht := Nat.div_eq_sub_div p.ha h
  rw [List.length_drop]
  omega

theorem complete_limit (p : Format) {n : Nat} {xs : List Nat}
    (h : xs.length≤(n+1)*p.a) :
    (xs.drop (completeChunks p n xs*p.a)).length≤p.a := by
  rw [List.length_drop]
  unfold completeChunks
  rcases Nat.le_total n (xs.length/p.a) with hl|hr
  · rw [Nat.min_eq_left hl]
    rw [Nat.succ_mul] at h; omega
  rw [Nat.min_eq_right hr]
  have ht := Nat.div_add_mod' xs.length p.a
  have hu := Nat.mod_lt xs.length p.ha
  omega

theorem fill_count (p : Format) (n : Nat) (xs : List Nat) :
    (Acc.fill p n xs).full.length=completeChunks p n xs := by
  induction n generalizing xs with
  | zero => simp [Acc.fill,completeChunks]
  | succ n ih =>
    by_cases h : xs.length<p.a
    · rw [Acc.fill,ite_eq_left h,chunks_zero _ _ h]; rfl
    rw [Acc.fill,ite_eq_right h,chunks_succ _ _ (Nat.le_of_not_lt h)]
    exact congrArg (·+1) (ih _)

theorem fill_last (p : Format) (n : Nat) (xs : List Nat) :
    (Acc.fill p n xs).last=p.code (xs.drop (completeChunks p n xs*p.a)) := by
  induction n generalizing xs with
  | zero => simp [Acc.fill,completeChunks]
  | succ n ih =>
    by_cases h : xs.length<p.a
    · simp [Acc.fill,h,chunks_zero p _ h]
    rw [Acc.fill,ite_eq_right h,chunks_succ _ _ (Nat.le_of_not_lt h),Nat.succ_mul,Nat.add_comm _ p.a,
      ←List.drop_drop]
    exact ih _

theorem fill_field (p : Format) (n : Nat) (xs : List Nat) (j : Nat) :
    nth (Acc.fill p n xs).full j =
      if j<completeChunks p n xs then p.code ((xs.drop (j*p.a)).take p.a) else 0 := by
  induction n generalizing xs j with
  | zero => simp [Acc.fill,completeChunks,nth]
  | succ n ih =>
    by_cases h : xs.length<p.a
    · simp [Acc.fill,h,chunks_zero p _ h,nth]
    rw [Acc.fill,ite_eq_right h,chunks_succ _ _ (Nat.le_of_not_lt h)]
    cases j with
    | zero => simp [nth]
    | succ j =>
      simp only [Nat.succ_lt_succ_iff,Nat.succ_mul,Nat.add_comm _ p.a,←List.drop_drop]
      exact ih _ _

end RangeMode.AG
