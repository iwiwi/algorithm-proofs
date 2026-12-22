module

public import RangeMode.Menus

@[expose] public section

namespace RangeMode.Patch
open Probe

/-- Candidate descriptions with unrestricted information in all the
individual endpoint lists. The family of patches can depend on every
entry of the input. Budgets hold in expectation for each endpoint
or query individually. A free oracle may select the best eligible key. -/
structure Covers (A : List Nat) (S t seeds : Nat) (draw : Nat → Advice) : Prop where
  pos : 0 < seeds
  size : total seeds (fun s => (draw s).patches.length) ≤ seeds*S
  left : ∀ l < A.length, total seeds (fun s => ((draw s).left l).length) ≤ seeds*t
  right : ∀ r, 0 < r → r ≤ A.length →
    total seeds (fun s => ((draw s).right r).length) ≤ seeds*t
  overlap : ∀ l r, l < r → r ≤ A.length →
    total seeds (fun s => load (draw s).patches l r) ≤ seeds*t
  success : ∀ l r, l < r → r ≤ A.length → ∃ ok : Nat → Bool,
    (∀ s < seeds, ok s = true → ∃ z, Exact A l r z ∧ (draw s).Eligible l r z) ∧
    2*seeds ≤ 3*total seeds (fun s => bit (ok s))

def Works (n S t : Nat) : Prop :=
  ∀ A : List Nat, A.length = n → (∀ x ∈ A, x < n) →
  ∃ seeds draw, Covers A S t seeds draw

/-- Every returned key encodes a prescribed value on the indicated grid.
The coordinates can be in either increasing or decreasing order. -/
structure Encodes (A : List Nat) (p q : Nat) (L H code : Nat → Nat) : Prop where
  left : Ordered q L
  right : Ordered q H
  valid : ∀ i < q, ∀ j < q, L i < H j ∧ H j ≤ A.length
  key : ∀ i < q, ∀ j < q, ∀ z, Exact A (L i) (H j) z → code z = value p i j

namespace Encodes
variable {A : List Nat} {p q S t seeds f : Nat} {L H code : Nat → Nat}
    {draw : Nat → Advice}

theorem pointwise (h : Encodes A p q L H code) (hc : Covers A S t seeds draw)
    {i j : Nat} (hi : i < q) (hj : j < q) :
    2*seeds ≤ 3*total seeds (fun s => (draw s).hits code (L i) (H j) (value p i j)) := by
  obtain ⟨hl,hr⟩ := h.valid i hi j hj
  obtain ⟨ok,hok,hb⟩ := hc.success _ _ hl hr
  apply Nat.le_trans hb; apply Nat.mul_le_mul_left; apply total_le
  intro s hs
  cases he : ok s
  · exact Nat.zero_le _
  obtain ⟨z,hz,hu⟩ := hok s hs he
  rw [← h.key _ hi _ hj z hz]
  exact Advice.eligible_hit code hu

theorem hits_lower (h : Encodes A p q L H code) (hc : Covers A S t seeds draw) :
    q^2*(2*seeds) ≤
      3*total seeds (fun s => square q fun i j => (draw s).hits code (L i) (H j) (value p i j)) := by
  have hv := square_le (q := q) fun _ hi _ hj => pointwise h hc hi hj
  rw [square_const,square_scale,square_flip] at hv
  exact hv

theorem hits_upper (h : Encodes A p q L H code) (hc : Covers A S t seeds draw)
    (hq : q = f*2^p) :
    2^p * total seeds (fun s => square q fun i j => (draw s).hits code (L i) (H j) (value p i j))
      ≤ seeds * (4*2^p*S + 6*(q^2*t)) := by
  have hu := total_le (n := seeds) fun s _ => Advice.coverage h.left h.right hq (draw s) code
  rw [total_scale,total_add,total_scale,total_add,total_add,total_scale,total_scale] at hu
  have hl : total seeds (fun s => total q (fun i => ((draw s).left (L i)).length)) ≤ q*(seeds*t) := by
    rw [total_flip]
    apply total_bound; intro i hi
    obtain ⟨ha,hb⟩ := h.valid i hi i hi
    exact hc.left _ (by omega)
  have hr : total seeds (fun s => total q (fun j => ((draw s).right (H j)).length)) ≤ q*(seeds*t) := by
    rw [total_flip]
    apply total_bound; intro j hj
    obtain ⟨ha,hb⟩ := h.valid j hj j hj
    exact hc.right _ (by omega) hb
  have ho : total seeds (fun s => square q fun i j => load (draw s).patches (L i) (H j)) ≤
      q^2*(seeds*t) := by
    rw [← square_flip,← square_const]
    apply square_le
    intro i hi j hj
    exact hc.overlap _ _ (h.valid i hi j hj).1 (h.valid i hi j hj).2
  have hb := Nat.add_le_add (Nat.mul_le_mul_left q (Nat.add_le_add hl hr))
    (Nat.add_le_add (Nat.mul_le_mul_left (4*2^p) hc.size) (Nat.mul_le_mul_left 4 ho))
  apply Nat.le_trans (Nat.le_trans hu hb)
  exact Nat.le_of_eq (by grind)

theorem lower (h : Encodes A p q L H code) (hc : Covers A S t seeds draw)
    (hq : q = f*2^p) (ht : 36*t ≤ 2^p) : q^2 ≤ 8*S := by
  have hl := Nat.mul_le_mul_left (2^p) (hits_lower h hc)
  have hu := Nat.mul_le_mul_left 3 (hits_upper h hc hq)
  rw [Nat.mul_left_comm (2^p) 3] at hl
  have he := Nat.le_trans hl hu
  have hx : 2 * (2^p*q^2) ≤ 12 * (2^p*S) + 18 * (q^2*t) := by
    apply Nat.le_of_mul_le_mul_left _ hc.pos
    calc
      _ = 2^p * (q^2*(2*seeds)) := by grind
      _ ≤ _ := he
      _ = _ := by grind
  have hy := Nat.mul_le_mul_left (q^2) ht
  rw [Nat.mul_left_comm (q^2) 36,Nat.mul_comm (q^2) (2^p)] at hy
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^p from Nat.pow_pos (by decide))
  rw [Nat.mul_left_comm (2^p) 8]
  omega

end Encodes
end RangeMode.Patch
