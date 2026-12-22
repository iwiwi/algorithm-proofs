module

public import RangeMode.CrossBounds

@[expose] public section

namespace RangeMode.Cross
open Probe Packed Thin Digits Deep

def coefficient (c : Bulk.Core) := (Shape.cost c)^2*(2*factor c)^3*32

/-- Simultaneous low and high index. Includes the fixed shared h cells
and explicit budgets for the two extra packed words used on the low side. -/
theorem crossing (c : Bulk.Core) (h : Nat) {n : Nat} (hp : 0 < n)
    (hn : thresholdL c ≤ n.log2+1) (hh : h ≤ n) :
    let L := n.log2+1
    ∃ (p : Grid) (z : Config), p.Joint z ∧ z.frame.p.l ≤ L+1 ∧
    p.words z n+h ≤ 2486*n ∧ p.s.w^p.s.w ≤ z.B ∧ (p.s.U+1)^p.s.w ≤ z.B ∧
    ∀ A : List Nat, A.length = n →
    ∀ mem : Mem, Agrees (p.body z n) mem (p.build z A) →
    ∀ l r, l < r → r ≤ n →
      let x := p.query z n mem l r
      Exact A l r x.val ∧ x.time^2*L^3 ≤ coefficient c*n*(height L+1)*(L.log2+1)^2 := by
  intro L
  obtain ⟨b,hc,hl,hu,hf,hs,hj⟩ := provision c hn
  have low : n < b.e.N :=
    Nat.lt_of_lt_of_le (cutoff n hp).1 (Nat.pow_le_pow_right (by decide) hl)
  have up : b.e.N ≤ 4*n := by
    apply Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) hu)
    rw [Nat.pow_succ']
    have := (cutoff n hp).2; omega
  refine ⟨b.p,b.e.config,b.joint,hu,by have := b.space n; omega,b.lower,b.deltas,?_⟩
  intro A ha mem hm l r hl hr
  have he : A.length < b.e.config.Q*b.e.config.B := by rw [ha,b.e.allocated]; exact low
  obtain ⟨hx,ht⟩ := Grid.query_spec b.joint he (ha.symm ▸ hm) hl (ha.symm ▸ hr)
  rw [ha] at ht hx
  refine ⟨hx,?_⟩
  have ht' := Nat.le_trans ht b.time
  rw [← hc] at hf ⊢
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ht' 2))
  rw [Nat.mul_pow,Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Shape.rate up hf hs hj))
  unfold coefficient
  exact Nat.le_of_eq (by simp only [Nat.mul_assoc,L])

end RangeMode.Cross
