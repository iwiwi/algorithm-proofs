module

public import RangeMode.ThinnerSpace

@[expose] public section

namespace RangeMode.Thinner
open Probe Packed Thin Digits Deep Fringe Ladder

theorem rate {a : Params} {n L : Nat} (h : a.e.N ≤ 4*n)
    (hf : L ≤ 2*factor a.e.c*a.e.t) :
    a.e.A^2*L^3 ≤ (2*factor a.e.c)^3*4*n := by
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hf 3))
  rw [Nat.mul_pow,Nat.mul_left_comm,a.rate,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ h

def coefficient (c : Bulk.Core) := (Params.factorT c)^2*(2*factor c)^3*4

/-- Exact deterministic online queries, counting the variable-size
exceptions as well as the other tables. The work inequality is pointwise.
The fixed h pays for constant arithmetic tables. -/
theorem online (c : Bulk.Core) (h : Nat) {n : Nat} (hp : 0 < n)
    (hn : Ladder.thresholdL c ≤ n.log2+1) (hh : h ≤ n) :
    let L := n.log2+1
    ∃ z : Board, z.p.a.b.p.l ≤ L+1 ∧
    ∀ A : List Nat, A.length = n → z.words A+h ≤ 2632*n ∧
    ∀ mem : Mem, Agrees (z.body A) mem (z.write A) →
    ∀ l r, l < r → r ≤ n →
      let x := z.query n mem l r
      Exact A l r x.val ∧ x.time^2*L^3 ≤ coefficient c*n := by
  intro L
  obtain ⟨s,hc,hl,hu,hf,_⟩ := Ladder.provision c hn
  let a := useScale s
  have low : n < a.e.N :=
    Nat.lt_of_lt_of_le (cutoff n hp).1 (Nat.pow_le_pow_right (by decide) hl)
  have up : a.e.N ≤ 4*n := by
    apply Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) hu)
    rw [Nat.pow_succ']
    have := (cutoff n hp).2; omega
  refine ⟨a.board,hu,?_⟩
  intro A ha
  refine ⟨by have := a.space A; omega,?_⟩
  intro mem hm l r hl hr
  have he : A.length < a.board.Q*a.board.B := by
    change A.length < a.common.Q*a.common.B
    rw [ha,a.covered]; change n < a.Q*a.e.A; rw [a.QB]; exact low
  obtain ⟨hx,ht⟩ := Board.query_spec (z := a.board) he hm hl (ha.symm ▸ hr)
  rw [ha] at ht hx
  refine ⟨hx,?_⟩
  have ht' := Nat.le_trans ht a.time
  change a.e.c = c at hc
  rw [← hc] at hf ⊢
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ht' 2))
  rw [Nat.mul_pow,Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (rate (a := a) up hf))
  unfold coefficient
  exact Nat.le_of_eq (by simp only [Nat.mul_assoc])

end RangeMode.Thinner
