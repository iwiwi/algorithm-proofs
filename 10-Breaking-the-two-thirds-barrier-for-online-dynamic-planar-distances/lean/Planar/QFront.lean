module
public import Planar.QCharge

@[expose] public section

namespace Planar.QPiece
open Planar.QCircuit.Layout
open scoped Classical

variable {p : Piece} {k : Phase} {d t : Nat}

inductive Frontier (d t : Nat) : Piece → Phase → Type 1 where
  | stop {p : Piece} {k : Phase} (h : fits p d t) : Frontier d t p k
  | branch {p : Piece} {k : Phase} (no : ¬fits p d t) (s : p.Split k)
      (l : Frontier d t (s.piece false) (next k))
      (r : Frontier d t (s.piece true) (next k)) : Frontier d t p k

noncomputable def build (d t : Nat) (pt : 0 < t) (p : Piece) (k : Phase) : Frontier d t p k :=
  if hit : fits p d t then .stop hit else
    let s := p.split k (volume_large pt hit)
    .branch hit s (build d t pt (s.piece false) (next k))
      (build d t pt (s.piece true) (next k))
termination_by fuel p k
decreasing_by all_goals exact decrease (Nat.le_of_lt (split_min pt hit)) _ _

namespace Frontier

noncomputable def leaves : {p : Piece} → {k : Phase} → Frontier d t p k → Nat
  | _, _, .stop _ => 1
  | _, _, .branch _ _ l r => l.leaves + r.leaves

noncomputable def nodes : {p : Piece} → {k : Phase} → Frontier d t p k → Nat
  | _, _, .stop _ => 0
  | _, _, .branch _ _ l r => l.nodes+r.nodes+1

noncomputable def depth : {p : Piece} → {k : Phase} → Frontier d t p k → Nat
  | _, _, .stop _ => 0
  | _, _, .branch _ _ l r => max l.depth r.depth + 1

noncomputable def internal : {p : Piece} → {k : Phase} → Frontier d t p k → Nat
  | _, _, .stop _ => 0
  | p, _, .branch _ _ l r => l.internal+r.internal+mass t p

noncomputable def exposed : {p : Piece} → {k : Phase} → Frontier d t p k → Nat
  | p, _, .stop _ => mass t p
  | _, _, .branch _ _ l r => l.exposed+r.exposed

theorem count (u : Frontier d t p k) : u.leaves = u.nodes+1 := by
  induction u with
  | stop => rfl
  | branch _ _ _ _ l r => rw [leaves,nodes,l,r]; omega

theorem stack (u : Frontier d t p k) (pt : 0 < t) : u.depth ≤ fuel p k := by
  induction u with
  | stop => exact Nat.zero_le _
  | branch no s _ _ l r =>
    have b := Nat.le_of_lt (split_min pt no)
    have := decrease b s false
    have := decrease b s true
    rw [depth]
    omega

theorem charges (u : Frontier d t p k) : area d t * u.nodes ≤ u.internal := by
  induction u with
  | stop => rw [nodes,internal,Nat.mul_zero]; exact Nat.le_refl _
  | branch no s _ _ l r =>
    have := threshold no
    rw [nodes,internal,Nat.mul_add,Nat.mul_one,Nat.mul_add]
    omega

theorem integrated {a b c n : Nat} (e : 2*d*(b+c) ≤ (2*d+1)*a) (small : n ≤ d)
    (pos : 0 < n) :
    2*(n-1)*b + 2*(n-1)*c + a ≤ 2*n*a ∧
    (d+(n-1))*b+(d+(n-1))*c ≤ (d+n)*a := by
  have f : ∀ j, j ≤ 2*d → j*(b+c) ≤ (j+1)*a := by
    intro j le
    have t : b+c ≤ a ∨ a ≤ b+c := by omega
    rcases t with q|q
    · exact Nat.mul_le_mul (by omega) q
    · have u := Nat.mul_le_mul_left (2*d-j) q
      rw [Nat.sub_mul,Nat.sub_mul] at u
      rw [Nat.add_mul,Nat.one_mul] at e ⊢
      have := Nat.mul_le_mul_right a le
      have := Nat.mul_le_mul_right (b+c) le
      omega
  constructor
  · rw [←Nat.mul_add]
    have t := f (2*(n-1)) (by omega)
    have eq : 2*n = (2*(n-1)+1)+1 := by omega
    rw [eq,Nat.add_mul (2*(n-1)+1) 1,Nat.one_mul]
    exact Nat.add_le_add_right t _
  · rw [←Nat.mul_add]
    have t := f (d+(n-1)) (by omega)
    rwa [show d+(n-1)+1 = d+n by omega] at t

theorem paid (u : Frontier d t p k) (pt : 0 < t) (cap : fuel p k ≤ d) :
    u.internal ≤ 2*fuel p k*mass t p ∧ d*u.exposed ≤ (d+fuel p k)*mass t p := by
  induction u with
  | stop =>
    rw [internal,exposed]
    exact ⟨Nat.zero_le _,Nat.mul_le_mul_right _ (Nat.le_add_right _ _)⟩
  | @branch p k no s l r il ir =>
    have b := Nat.le_of_lt (split_min pt no)
    have a := decrease b s false
    have z := decrease b s true
    have step := integrated (budget pt no s) cap (by omega)
    obtain ⟨l1,l2⟩ := il (by omega)
    obtain ⟨r1,r2⟩ := ir (by omega)
    rw [internal,exposed,Nat.mul_add d l.exposed]
    refine ⟨Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add
        (Nat.le_trans l1 (Nat.mul_le_mul_right _ ?_))
        (Nat.le_trans r1 (Nat.mul_le_mul_right _ ?_))) _) step.1,
      Nat.le_trans (Nat.add_le_add
        (Nat.le_trans l2 (Nat.mul_le_mul_right _ ?_))
        (Nat.le_trans r2 (Nat.mul_le_mul_right _ ?_))) step.2⟩ <;> omega

theorem full (u : Frontier d t p k) (pt : 0 < t) (pos : 0 < d) (cap : fuel p k ≤ d) :
    u.exposed ≤ 2*mass t p ∧
    area d t*u.leaves ≤ area d t+2*d*mass t p ∧ u.depth ≤ d := by
  obtain ⟨a,b⟩ := u.paid pt cap
  have low := Nat.le_trans (u.stack pt) cap
  have high : d*u.exposed ≤ d*(2*mass t p) := by
    rw [←Nat.mul_assoc]
    exact Nat.le_trans b (Nat.mul_le_mul_right _ (by omega))
  have hi := Nat.le_trans (Nat.le_trans u.charges a)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 cap))
  rw [u.count,Nat.mul_add,Nat.mul_one]
  exact ⟨Nat.le_of_mul_le_mul_left high pos,by omega,low⟩

end Frontier
end Planar.QPiece
