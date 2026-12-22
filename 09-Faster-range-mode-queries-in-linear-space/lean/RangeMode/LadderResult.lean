module

public import RangeMode.LadderSpace

@[expose] public section

namespace RangeMode.Ladder
open Probe Packed Thin Digits Deep Fringe

theorem rate {a : Scale} {n L : Nat} (h : a.e.N ≤ 4*n)
    (hf : L ≤ 2*factor a.e.c*a.e.t) (hs : a.e.S ≤ 2*(height L+1)) :
    a.e.B^2*L^3 ≤ (2*factor a.e.c)^3*16*n*(height L+1)^2 := by
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hf 3))
  rw [Nat.mul_pow,Nat.mul_left_comm,a.rate]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul h (Nat.pow_le_pow_left hs 2)))
  rw [Nat.mul_pow 2 _ 2,show (2:Nat)^2=4 by decide,show (16:Nat) = 4*4 by decide]
  exact Nat.le_of_eq (by ac_rfl)

def coefficient (c : Bulk.Core) := (Scale.factorT c)^2*(2*factor c)^3*16

/-- Deterministic exact answers at all online intervals in a single
linear-space layout. The algorithm-level time is bounded pointwise.
The constant h accounts for fixed arithmetic tables. -/
theorem online (c : Bulk.Core) (h : Nat) {n : Nat} (hp : 0 < n)
    (hn : thresholdL c ≤ n.log2+1) (hh : h ≤ n) :
    let L := n.log2+1
    ∃ z : Index, z.s.p.b.p.l ≤ L+1 ∧ z.words n+h ≤ 3624*n ∧
    ∀ A : List Nat, A.length = n →
    ∀ mem : Mem, Agrees (z.body n) mem (z.write A) →
    ∀ l r, l < r → r ≤ n →
      let x := z.query n mem l r
      Exact A l r x.val ∧ x.time^2*L^3 ≤ coefficient c*n*(height L+1)^2 := by
  intro L
  obtain ⟨a,hc,hl,hu,hf,hs⟩ := provision c hn
  have low : n < a.e.N :=
    Nat.lt_of_lt_of_le (cutoff n hp).1 (Nat.pow_le_pow_right (by decide) hl)
  have up : a.e.N ≤ 4*n := by
    apply Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) hu)
    rw [Nat.pow_succ']
    have := (cutoff n hp).2; omega
  refine ⟨a.index,hu,by have := a.space n; omega,?_⟩
  intro A ha mem hm l r hl hr
  have he : A.length < a.index.Q*a.index.B := by rw [ha,a.covered]; exact low
  obtain ⟨hx,ht⟩ := Index.query_spec he (ha.symm ▸ hm) hl (ha.symm ▸ hr)
  rw [ha] at ht hx
  refine ⟨hx,?_⟩
  have ht' := Nat.le_trans ht a.time
  rw [← hc] at hf ⊢
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ht' 2))
  rw [Nat.mul_pow,Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (rate up hf hs))
  unfold coefficient
  exact Nat.le_of_eq (by simp only [Nat.mul_assoc,L])

end RangeMode.Ladder
