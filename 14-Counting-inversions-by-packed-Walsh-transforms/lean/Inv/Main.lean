module

public import Inv.Program
public import Inv.Problem

@[expose] public section
namespace Inv

theorem countLower (x : Nat) (xs : List Nat) :
    total xs.length (fun i => if xs[i]?.getD 0 < x then 1 else 0) =
      xs.countP (fun y => decide (y < x)) := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    rw [List.length_cons,total_tail,List.countP_cons]
    simp only [List.getElem?_cons_zero,Option.getD_some,List.getElem?_cons_succ,ih,
      decide_eq_true_eq]
    omega

theorem inversion_count (xs : List Nat) : inversions xs = count xs := by
  change total xs.length (fun i => total xs.length (fun j =>
    if i < j ∧ xs[j]?.getD 0 < xs[i]?.getD 0 then 1 else 0)) = count xs
  induction xs with
  | nil => simp [count,pairs]
  | cons x xs ih =>
    rw [List.length_cons,total_tail,total_tail]
    simp only [List.getElem?_cons_zero,Option.getD_some,List.getElem?_cons_succ,
      Nat.lt_irrefl,false_and,ite_false,Nat.zero_add,Nat.zero_lt_succ,true_and,
      countLower]
    rw [show count (x::xs) = xs.countP (fun y => decide (y < x)) + count xs by rfl]
    congr 1
    rw [← ih]
    apply total_congr
    intro i _
    rw [total_tail]
    simp

namespace RAM

theorem timeBound (n : Nat) :
    (4200*((scale n).N*(scale n).L))^2 ≤ (8400*(n+1))^2 * (n.log2+1) := by
  let q := scale n
  have h : 4200*q.N ≤ 8400*(n+1) := by
    have : q.N ≤ 2*(n+1) := Scale.nbound n
    omega
  rw [← Nat.mul_assoc,Nat.mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left h _) (by rw [Nat.pow_two]; exact q.sqle)

/-- One finite program, valid even at n = 0. It computes the exact pair count
in worst-case O((n+1) sqrt(log(n+2))) operations with O(n+1) words.
The time estimate is squared to express it using natural numbers. -/
theorem count_inversions :
    ∃ p : Code, ∀ xs : List Nat, xs.Perm (List.range xs.length) →
      let n := xs.length
      let w := 16 * (n.log2 + 2)
      let s := 16 * 2^(n.log2 + 1)
      s ≤ 32*(n+1) ∧ 32*s ≤ 2^w ∧
      ∃ out t, Run w s p (init n) (start xs) out t ∧
        out 1 0 = inversions xs ∧ t^2 ≤ (8400*(n+1))^2 * (n.log2+1) := by
  refine ⟨program,?_⟩
  intro xs hp
  let q := scale xs.length
  have h := Scale.nbound xs.length
  have hs : q.s ≤ 32*(xs.length+1) := by
    change q.N ≤ 2*(xs.length+1) at h
    unfold Scale.s
    omega
  obtain ⟨v,hv,he⟩ := runProgram (q:=q) rfl hp
  exact ⟨hs,q.addrspace,v,_,hv,he.trans (inversion_count xs).symm,timeBound _⟩

/-- Deterministic interpreter corollary for the specified program. -/
theorem execute_correct {xs : List Nat} (hp : xs.Perm (List.range xs.length)) :
    let n := xs.length
    let res := execute program (init n) (start xs)
    res.1 1 0 = inversions xs ∧ res.2^2 ≤ (8400*(n+1))^2 * (n.log2+1) := by
  obtain ⟨v,hv,he⟩ := runProgram (q:=scale xs.length) rfl hp
  have ⟨hout,ht⟩ := hv.sound
  exact ⟨by rw [hout,he,inversion_count],
    Nat.le_trans (Nat.pow_le_pow_left ht _) (timeBound _)⟩

end RAM
end Inv
