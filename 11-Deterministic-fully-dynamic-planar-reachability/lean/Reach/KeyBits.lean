module
public import Reach.Descending

@[expose] public section

/-! Self-delimiting binary keys. The empty key denotes zero, and adding a bit to the right implements the two children of a binary heap. -/
namespace Reach.Alg
open Word
variable {I J K X Y Z : Type} {n c d i j k l x y z t : Nat}
variable {Γ : Env I} {Δ : Env J} {Ω : Env K}
variable [Store X] [Store Y] [Store Z] {f : I → X} {g : I → Y} {r : I → Z}
  {a b m : I → Nat}

theorem Quick.range (v : Quick Γ a) : Makes Γ (fun i => List.range (a i)) a := by
  have sm : bounded Γ.size (fun i => List.range (a i)) := by
    obtain ⟨c,h⟩ := v.bound.natOut
    exact bounded.list ⟨c,fun i x hx => Nat.lt_trans (List.mem_range.mp hx) (h i)⟩
  refine (v.descend (x:=fun n => n-1) (next:=fun n => n-1) sm rfl ?_
    (fun _ _ => Nat.sub_le ..) ?_).relax (by intro i; simp)
  · rintro (_|n) e
    · contradiction
    exact List.range_succ
  intro J Δ b q
  exact (q.sub (constant _ 1)).pair (q.sub (constant _ 1))

def parent (n : Nat) := (n-1)/2
def right (n : Nat) := decide ((n-1)%2 = 1)

def digits : Nat → List Bool
  | 0 => []
  | n+1 => digits (n/2) ++ [decide (n%2 = 1)]
termination_by n => n
decreasing_by omega

def undigits (l : List Bool) := l.foldl (fun n b => n*2 + (if b then 2 else 1)) 0

theorem digits_peel (n : Nat) (h : 0 < n) : digits n = digits (parent n) ++ [right n] := by
  cases n with
  | zero => contradiction
  | succ n => rw [digits]; rfl

theorem undigits_digits (n : Nat) : undigits (digits n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [digits]; rfl
    | succ n =>
      rw [digits,undigits,List.foldl_append]
      have e := ih (n/2) (by omega)
      unfold undigits at e
      simp only [e,List.foldl_cons,List.foldl_nil]
      split <;> simp_all <;> omega

theorem digits_unique (h : digits i = digits j) : i = j := by
  rw [←undigits_digits i,h,undigits_digits]

theorem digits_bound (h : i < 2^k) : (digits i).length ≤ k := by
  induction k generalizing i with
  | zero =>
    have e : i = 0 := by simpa using h
    rw [e,digits]; exact Nat.le_refl _
  | succ k ih =>
    rw [Nat.pow_succ] at h
    cases i with
    | zero => rw [digits]; exact Nat.zero_le _
    | succ n =>
      rw [digits,List.length_append,List.length_singleton]
      exact Nat.succ_le_succ (ih (by omega))

theorem binary_scale (i : Nat) (h : i < words n c) : (digits i).length ≤ c * log n := by
  apply digits_bound
  rw [Nat.mul_comm,Nat.pow_mul]
  apply Nat.lt_of_lt_of_le h
  exact Nat.pow_le_pow_left (Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self)
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))) _

theorem short_digits (h : bounded Γ.size a) :
    Soft Γ (fun i => (digits (a i)).length) (fun _ => 0) := by
  obtain ⟨c,q⟩ := h.natOut
  refine ⟨c+1,fun i => Nat.le_trans (binary_scale _ (q i)) ?_⟩
  rw [bill,Nat.mul_one,factor,Nat.pow_succ]
  exact Nat.mul_le_mul_right _ (Nat.le_of_lt (const_factor ..))

theorem Quick.digits (q : Quick Γ a) : Quick Γ (fun i => Alg.digits (a i)) := by
  have k : bounded Γ.size (fun i => Alg.digits (a i)) := by
    apply bounded.list
    refine ⟨1,fun i b _ => ?_⟩
    cases b
    · exact Nat.lt_trans (by decide) (const_words _ 1)
    · exact const_words _ 1
  apply Makes.fast _ (short_digits q.bound)
  apply q.descend (x:=right) (next:=parent) k (by rw [Alg.digits]) digits_peel
    (by intro n h; unfold parent; omega)
  intro J Δ b w
  have v := w.sub (constant _ 1)
  exact (v.div (constant _ 2)).pair v.parity

end Reach.Alg
