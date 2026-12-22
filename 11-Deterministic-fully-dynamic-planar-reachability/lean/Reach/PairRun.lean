module
public import Reach.Drop

@[expose] public section

/-! A run stores its intermediate matching decisions. Thirty levels
halve the number of edges, uniformly in the matching choices. -/
namespace Reach.Pairs
open Flux Decrement
variable {V E : Type} {p : Ends V E} {t m n : PredV E} {d : V → Nat}
    {U : List V} {L : List E} {x y z : V} {e f : E}

open Thirds Tape Boundary Centre
variable [DecidableEq V] {B C D : V → VertexTree V} {a b : Signal V}
  {i j k : Nat}

inductive Run (p : Ends V E) (L : List E) :
    (V → VertexTree V) → Nat → (V → VertexTree V) → Prop where
  | stop (B : V → VertexTree V) : Run p L B 0 B
  | more {B C : V → VertexTree V} {h : Nat} {m : PredV E} : full p L B m → Run p L (contract p B m) h C → Run p L B (h+1) C

theorem start (p : Ends V E) (L : List E) (B : V → VertexTree V) (h : Nat) :
    ∃ C, Run p L B h C := by
  induction h generalizing B with
  | zero => exact ⟨_,.stop _⟩
  | succ h ih =>
    obtain ⟨m,a,_⟩ := choose (empty (qends p B) (member (live p L B))
      (qdeg p L B)) (L := live p L B) (fun _ h => h)
    obtain ⟨C,r⟩ := ih (contract p B m)
    exact ⟨C,.more a r⟩

theorem Run.mid (r : Run p L B (i+j) C) :
    ∃ D, Run p L B i D ∧ Run p L D j C := by
  induction i generalizing B with
  | zero => rw [Nat.zero_add] at r; exact ⟨_,.stop _,r⟩
  | succ i ih =>
    rw [Nat.succ_add] at r
    cases r with
    | more a g =>
      obtain ⟨D,l,u⟩ := ih g
      exact ⟨_,.more a l,u⟩

theorem Run.parts (r : Run p L B i C) (s : Parts p L B k) :
    Parts p L C (k+i) := by
  induction r generalizing k with
  | stop => exact s
  | @more B C h m a r ih =>
    rw [show k + (h+1) = k+1+h by omega]
    exact ih (made s a.toMatching)

theorem Run.saving (r : Run p L B i C) (P : Pool p L U) (s : Parts p L B k) :
    (30+i)*(live p L C).length ≤ 30*(live p L B).length := by
  induction r generalizing k with
  | stop => exact Nat.le_refl _
  | @more B C h m a r ih =>
    have u := ih (made s a.toMatching)
    have b := one_step P s a
    rw [← Nat.add_assoc,Nat.add_mul (30+h),Nat.one_mul]
    rw [Nat.add_mul 30] at u ⊢
    omega

theorem Run.blocks (r : Run p L B (30*i) C) (P : Pool p L U) (s : Parts p L B k) :
    2^i*(live p L C).length ≤ (live p L B).length := by
  induction i generalizing B k with
  | zero => cases r; simp
  | succ i ih =>
    rw [Nat.mul_succ,Nat.add_comm] at r
    obtain ⟨D,q,g⟩ := r.mid
    have bound := Nat.mul_le_mul_left 2 (ih g (q.parts s))
    have h := q.saving P s
    rw [Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc]
    omega

def rounds (N : Nat) := 30*(N.log2+1)

theorem Run.finished (r : Run p L B (rounds U.length) C)
    (P : Pool p L U) (s : Parts p L B k) : live p L C = [] := by
  have u := r.blocks P s
  have b := active_count P.all (live_nd P.once) (s.projected P.tree)
  have z := List.length_filter_le (alive (qends p B) (live p L B)) U
  have ne := Nat.lt_log2_self (n:=U.length)
  apply List.length_eq_zero_iff.mp
  apply Classical.byContradiction
  intro g
  have h := Nat.mul_le_mul_left (2^(U.length.log2+1)) (show 1 ≤ (live p L C).length by omega)
  rw [Nat.mul_one] at h
  omega

end Reach.Pairs
