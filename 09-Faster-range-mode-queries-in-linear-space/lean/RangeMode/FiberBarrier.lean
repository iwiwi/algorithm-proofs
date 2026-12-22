module

public import RangeMode.FiberBall

@[expose] public section

namespace RangeMode.Fiber
open Probe Packed Thin Digits

namespace Lookup
variable {p : Panel}

/-- General degree-versus-independent-set estimate, with loops allowed. -/
theorem barrier (z : Lookup p) {r d : Nat} (hr : 3*r+1 < 2^(p.l+1)) :
    p.q ≤ d*z.S ∨ (d-1)^r ≤ z.S := by
  by_cases h : p.q ≤ d*z.S
  · exact Or.inl h
  exact Or.inr (Graph.growth z.local_ok hr (Nat.lt_of_not_ge h))

theorem third (z : Lookup p) {a : Nat} (ha : p.k ≤ 2^a)
    (hl : 3*(a*p.t)+1 < 2^(p.l+1)) : p.q ≤ 3*z.S := by
  rcases z.barrier (d := 3) hl with h|h
  · exact h
  apply Nat.le_trans (Nat.pow_le_pow_left ha p.t)
  rw [← Nat.pow_mul]
  change 2^(a*p.t) ≤ z.S at h
  omega

end Lookup

theorem enough {t s l : Nat} (h : s+l=t) {I : Bag} (ht : I.length ≤ l) :
    ∃ J : Bag, J.length=s ∧ J.Pairwise (· < ·) ∧ (∀ i ∈ J, i < t ∧ i ∉ I) := by
  let a := List.range t
  let x := a.filter fun i => decide (i ∈ I)
  let y := a.filter fun i => !(decide (i ∈ I))
  have hx : x.length ≤ I.length := count_sub
    (List.Nodup.sublist List.filter_sublist List.nodup_range)
    (fun _ hi => of_decide_eq_true (List.mem_filter.mp hi).2)
  have he : x.length+y.length=a.length := halves a _
  have ha : a.length=t := List.length_range
  have hy : s ≤ y.length := by omega
  refine ⟨y.take s,by rw [List.length_take,Nat.min_eq_left hy],?_,?_⟩
  · exact (List.pairwise_lt_range (n := t)).sublist
      ((List.take_sublist s y).trans List.filter_sublist)
  · intro i hi
    have hg := (List.take_sublist s y).subset hi
    simpa [y,a] using hg

end RangeMode.Fiber
