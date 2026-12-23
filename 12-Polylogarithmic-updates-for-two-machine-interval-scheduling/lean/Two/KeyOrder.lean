module
public import Two.Storage

@[expose] public section
namespace Two.RAM

open Machine

namespace Trie

def Ahead (d : Bool) (x y : List Bool) := (ordered d x y).1 = true

variable {d a b : Bool} {p q : List Bool}

@[simp] theorem front : Ahead d (a::p) (a::q) ↔ Ahead d p q := by
  simp [Ahead,ordered]

@[simp] theorem diverge : Ahead d (d::p) ((!d)::q) := by
  cases d <;> simp [Ahead,ordered]

@[simp] theorem diverge' : ¬Ahead d ((!d)::p) (d::q) := by
  cases d <;> simp [Ahead,ordered]

theorem head : Ahead d (a::p) (b::q) ↔ (a=b ∧ Ahead d p q) ∨ (a=d ∧ b=(!d)) := by
  cases a <;> cases b <;> cases d <;> simp [Ahead,ordered]

theorem complement (d : Bool) (p q : List Bool) :
    Ahead d (p.map Bool.not) (q.map Bool.not) ↔ Ahead (!d) p q := by
  induction p generalizing q with
  | nil => cases q <;> simp [Ahead,ordered]
  | cons a p ih =>
    cases q with
    | nil => simp [Ahead,ordered]
    | cons b q => simp only [List.map_cons,head,ih]; cases a <;> cases b <;> cases d <;> simp

theorem reverse (d : Bool) (p q : List Bool) :
    Ahead (!d) p q ↔ Ahead d q p := by
  induction p generalizing q with
  | nil => cases q <;> simp [Ahead,ordered]
  | cons a p ih =>
    cases q with
    | nil => simp [Ahead,ordered]
    | cons b q => rw [head,head,ih]; cases d <;> cases a <;> cases b <;> simp

end Trie

open Trie

variable {n m k j : Nat} {p q : List Bool}

theorem shorter (lt : k < j) (d : Bool) :
    Ahead d (digits k n p) (digits j m q) ↔ d = false := by
  induction k generalizing j n m p q with
  | zero =>
    cases j with
    | zero => omega
    | succ j => cases d <;> simp [digits,Ahead,ordered]
  | succ k ih =>
    cases j with
    | zero => omega
    | succ j => simp only [digits,front,ih (show k<j by omega)]

theorem equal_length (lo : 2^k ≤ n) (hi : n < 2^(k+1))
    (lo' : 2^k ≤ m) (hi' : m < 2^(k+1)) :
    Ahead false (digits k n p) (digits k m q) ↔ n<m ∨ (n=m ∧ Ahead false p q) := by
  induction k generalizing n m p q with
  | zero =>
    change 1 ≤ n at lo
    change 1 ≤ m at lo'
    change n < 2 at hi
    change m < 2 at hi'
    have e : n=m := by omega
    simp [e,digits]
  | succ k ih =>
    rw [Nat.pow_succ] at lo lo' hi hi'
    simp only [digits,front]
    rw [ih (by omega) (by omega) (by omega) (by omega),head]
    simp
    by_cases v : Ahead false p q <;> simp [v] <;> omega

theorem block_order (hn : n ≠ 0) (hm : m ≠ 0) :
    Ahead false (block n) (block m) ↔ n ≤ m := by
  have n₁ := Nat.log2_self_le hn
  have n₂ := Nat.lt_log2_self (n:=n)
  have m₁ := Nat.log2_self_le hm
  have m₂ := Nat.lt_log2_self (n:=m)
  unfold block
  by_cases h : n.log2 = m.log2
  · rw [← h] at m₁ m₂ ⊢
    rw [equal_length n₁ n₂ m₁ m₂]
    have a : Ahead false [] [] := rfl
    simp [a]; omega
  by_cases e : n.log2 < m.log2
  · have := (Nat.log2_lt hn).mp e
    rw [shorter e]
    exact iff_of_true rfl (Nat.le_trans (Nat.le_of_lt this) m₁)
  have a : m.log2 < n.log2 := by omega
  have := (Nat.log2_lt hm).mp a
  rw [← reverse false, shorter a]
  simp; omega

theorem ascending (x y : Int) : Ahead false (key x) (key y) ↔ x ≤ y := by
  cases x <;> cases y <;> simp only [key,front,complement,reverse]
  · rw [block_order (by omega) (by omega)]
    simp
  · simp [Ahead,ordered]; omega
  · simp [Ahead,ordered]; omega
  · rw [block_order (by omega) (by omega)]
    omega

theorem key_order (d : Bool) (x y : Int) :
    Ahead d (key x) (key y) ↔ if d then y ≤ x else x ≤ y := by
  cases d with
  | false => exact ascending x y
  | true => exact (reverse false ..).trans (ascending y x)

theorem digits_length (k n : Nat) (p : List Bool) :
    (digits k n p).length = 2*k+p.length+1 := by
  induction k generalizing n p <;> simp [digits, *] <;> omega

theorem key_length (x : Int) : (key x).length ≤ 2 * bits x := by
  cases x with
  | ofNat n =>
    have t : (n+1).log2 ≤ n.log2+1 := by
      have h := Nat.log2_self_le (show n+1 ≠ 0 by omega)
      have b := Nat.lt_log2_self (n:=n)
      by_cases u : (n+1).log2 ≤ n.log2+1
      · exact u
      have e := Nat.pow_le_pow_right (by decide : 0 < 2)
        (show n.log2+1+1 ≤ (n+1).log2 by omega)
      have f := Nat.le_trans e h
      rw [Nat.pow_succ] at f
      omega
    simp only [key,block,digits_length,List.length_nil,List.length_cons,bits,show (Int.ofNat n).natAbs=n from rfl]
    omega
  | negSucc n =>
    simp only [key,block,List.length_map,digits_length,List.length_nil,List.length_cons,bits,
      show (Int.negSucc n).natAbs=n+1 from rfl]
    omega

end Two.RAM
