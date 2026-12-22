module

public import RangeMode.TwinScaling

@[expose] public section

namespace RangeMode.Twin
open Probe Packed Thin Digits Deep Fringe Ladder Sweep

open Cross.Wide (factorW cutoffW)

theorem correct {z : Params} {H L n T : Nat} {c : Bulk.Core}
    (h : Choice c H L T z) (hn : n < 2^L) {A : List Nat} (ha : A.length = n)
    {mem : Mem} (hm : Agrees (z.board.body A) mem (z.board.write A))
    {l r : Nat} (hl : l < r) (hr : r ≤ n) :
    let x := z.board.query n mem l r
    Exact A l r x.val ∧ x.time ≤ Params.factorT c*z.B := by
  have he : A.length < z.board.Q*z.board.B := by
    change A.length < z.common.Q*z.common.B
    rw [ha,z.covered,z.QB,Params.N,h.top]; exact hn
  obtain ⟨hx,ht⟩ := Board.query_spec (z := z.board) he hm hl (ha.symm ▸ hr)
  rw [ha] at hx ht
  rw [← h.core]; exact ⟨hx,Nat.le_trans ht z.time⟩

/-- Space and query tradeoff for polynomial budgets. -/
theorem tradeoff (c : Bulk.Core) (h H : Nat) {n T : Nat}
    (hH : 0 < H) (hn : 0 < n) (ht : 0 < T) (hh : h ≤ n)
    (hl : cutoffW c H ≤ n.log2+1) (hb : n.log2+1 ≤ H*T.log2) :
    let L := n.log2+1
    ∃ z : Params, z.L = L ∧ z.B ≤ T ∧ z.Q*z.B = 2^L ∧
    (z.W ≤ 4*n ∨ z.W*T^2*L^4 ≤ 4*coeff c H*n^2*(L.log2+1)^2) ∧
    ∀ A : List Nat, A.length = n → z.board.words A+h ≤ 18*n+149*z.W ∧
    ∀ mem : Mem, Agrees (z.board.body A) mem (z.board.write A) →
    ∀ l r, l < r → r ≤ n →
      let x := z.board.query n mem l r
      Exact A l r x.val ∧ x.time ≤ Params.factorT c*z.B := by
  intro L
  obtain ⟨z,hz⟩ := provision c hH hl ht hb
  obtain ⟨lo,hi⟩ := Deep.cutoff n hn
  refine ⟨z,hz.top,hz.small,by rw [z.QB,Params.N,hz.top],?_,?_⟩
  · rcases hz.large with hx | hx
    · right
      apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Nat.le_of_lt hx) 2)))
      rw [Nat.mul_assoc 4,Nat.mul_assoc 4]
      apply Nat.le_trans _ (Nat.mul_le_mul_left 4 (scaling hz hi))
      rw [Nat.mul_pow 2 z.B,show (2:Nat)^2=4 by decide,Nat.mul_left_comm z.W]
      rw [Nat.mul_assoc 4]; exact Nat.le_refl _
    · left; omega
  · intro A ha
    exact ⟨by have := z.space A; omega,fun _ hm _ _ hu hv => correct hz lo ha hm hu hv⟩

def coefficient (c : Bulk.Core) := (Params.factorT c)^2*coeff c 1

/-- Intersect the two records and evaluate the short corrections and block.
Includes exception words, directory space, and a fixed auxiliary budget h. -/
theorem online (c : Bulk.Core) (h : Nat) {n : Nat} (hp : 0 < n)
    (hn : cutoffW c 1 ≤ n.log2+1) (hh : h ≤ n) :
    let L := n.log2+1
    ∃ z : Board, z.p.a.b.p.l = L ∧
    ∀ A : List Nat, A.length = n → z.words A+h ≤ 614*n ∧
    ∀ mem : Mem, Agrees (z.body A) mem (z.write A) →
    ∀ l r, l < r → r ≤ n →
      let x := z.query n mem l r
      Exact A l r x.val ∧ x.time^2*L^4 ≤ coefficient c*n*(L.log2+1)^2 := by
  intro L
  obtain ⟨z,hz⟩ := provision c (by decide : 0 < 1) hn
    (Nat.pow_pos (by decide) : 0 < 2^L) (by rw [Nat.log2_two_pow,Nat.one_mul]; exact Nat.le_refl _)
  obtain ⟨lo,hi⟩ := Deep.cutoff n hp
  have hw := linear hz hi
  have hw' : n ≤ z.W := Nat.le_trans (Nat.le_of_lt lo) (by rw [← hz.top]; exact z.NW)
  refine ⟨z.board,hz.top,?_⟩
  intro A ha
  refine ⟨by have := z.space A; omega,?_⟩
  intro mem hm l r hl hr
  obtain ⟨hx,ht⟩ := correct hz lo ha hm hl hr
  refine ⟨hx,?_⟩
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ht 2))
  have he : z.B^2*L^4 ≤ coeff c 1*n*(L.log2+1)^2 := by
    apply Nat.le_of_mul_le_mul_left _ hp
    apply Nat.le_trans (Nat.mul_le_mul_right _ hw')
    rw [← Nat.mul_assoc z.W]
    apply Nat.le_trans (scaling hz hi)
    rw [Nat.pow_two]; exact Nat.le_of_eq (by ac_rfl)
  rw [Nat.mul_pow,Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left _ he)
  unfold coefficient; exact Nat.le_of_eq (by ac_rfl)

end RangeMode.Twin
