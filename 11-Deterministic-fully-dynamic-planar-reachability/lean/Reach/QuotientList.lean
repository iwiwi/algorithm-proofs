module
public import Reach.SparseList

@[expose] public section

/-! Repeated halving enumerates the nonzero quotients, with zero appended for the terminal special comparison. -/
namespace Reach.Compare
open Alg Word
variable {x y z w i j k m n : Nat} {I X Y Z : Type} {Γ : Env I} {a b : I → Nat}

def halves (x : Nat) : List Nat :=
  if x = 0 then [] else x :: halves (x/2)
termination_by x
decreasing_by omega

def levels (x : Nat) := halves x ++ [0]

theorem halves_le (x : Nat) : ∀ u ∈ halves x, u ≤ x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rw [halves]
    split
    · simp
    rename_i t
    intro u h
    rcases List.mem_cons.mp h with rfl|h
    · exact Nat.le_refl _
    exact Nat.le_trans (ih _ (by omega) u h) (Nat.div_le_self ..)

theorem halves_size (h : x < 2^k) : (halves x).length ≤ k := by
  induction k generalizing x with
  | zero =>
    have e : x=0 := by simpa using h
    rw [halves,ite_eq_left e]; exact Nat.le_refl _
  | succ k ih =>
    rw [Nat.pow_succ] at h
    rw [halves]
    split
    · exact Nat.zero_le _
    rw [List.length_cons]
    exact Nat.succ_le_succ (ih (by omega))

theorem short_halves (q : Quick Γ a) : TinyCost Γ (fun i => (halves (a i)).length) := by
  obtain ⟨c,h⟩ := q.bound.natOut
  apply tiny_of_factor
  refine ⟨c+1,fun i => ?_⟩
  have v : a i < 2^(c * log (Γ.size i)) := by
    rw [Nat.mul_comm,Nat.pow_mul]
    exact Nat.lt_of_lt_of_le (h i) (Nat.pow_le_pow_left
      (Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self)
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))) _)
  rw [factor,Nat.pow_succ]
  exact Nat.le_trans (halves_size v) (Nat.mul_le_mul_right _ (Nat.le_of_lt (const_factor ..)))

theorem fast_halves : Sparse halves := by
  intro I Γ a q
  have k := short_halves q
  have v : bounded Γ.size (fun i => (halves (a i)).reverse) := by
    obtain ⟨c,t⟩ := q.bound.natOut
    exact bounded.list ⟨c,fun i x h =>
      Nat.lt_of_le_of_lt (halves_le _ _ (List.mem_reverse.mp h)) (t i)⟩
  have e : Few Γ (fun i => (halves (a i)).reverse) := by
    have len : TinyCost Γ (fun i => (halves (a i)).reverse.length) := k.ofLe (by intro i; simp)
    refine ⟨(q.descend (L:=fun x => (halves x).reverse) (x:=id) (next:=fun x => x/2) v ?_ ?_ (fun _ _ => Nat.div_le_self ..)
      (fun _ _ h => (h.div (constant _ 2)).pair h)).fast len,len⟩
    · rw [halves]; simp
    · intro n p; rw [halves,ite_eq_right (by omega : n ≠ 0),List.reverse_cons]; rfl
  exact ⟨e.reverse.read.congr (by intro i; simp),k⟩

theorem fast_levels : Sparse levels :=
  fun q => (fast_halves q).append (single (constant _ 0))

end Reach.Compare
