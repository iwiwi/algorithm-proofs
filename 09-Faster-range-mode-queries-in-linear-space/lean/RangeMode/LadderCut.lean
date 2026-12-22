module

public import RangeMode.LadderSpan

@[expose] public section

namespace RangeMode.Ladder
open Probe Packed Thin Digits Deep Fringe

namespace Span

theorem missed {p : Span} {A : List Nat} {i j x : Nat} (hp : 0 < mass A p.B i j x)
    (hl : p.block A x i = 0) (hr : p.block A x (j-1) = 0) :
    mass A p.B i j x ≤ p.inner A i j := by
  have hij : i < j := by
    by_cases h : i < j
    · exact h
    · have := mass_top A p.B i j x
      rw [blank A _ (by omega)] at this; omega
  have hleft : mass A p.B i (p.hi i) x ≤ 0 :=
    Nat.le_trans (mass_le (p.low i) (Nat.le_refl _)) (Nat.le_of_eq hl)
  have hj' : 0 < j := by omega
  have hright : mass A p.B (p.lo j) j x ≤ 0 := Nat.le_trans
    (mass_le (last hj' (p := p)).1 (last hj' (p := p)).2) (Nat.le_of_eq hr)
  have hu := Nat.le_of_lt (p.up i)
  have hv := p.low j
  have hi : p.hi i ≤ j := by
    by_cases hf : j ≤ p.hi i
    · have hh := mass_le (A := A) (B := p.B) (x := x) (Nat.le_refl i) hf; omega
    · omega
  have h₁ := split_mass A p.B x hu hi
  have hv' : p.hi i ≤ p.lo j := by
    by_cases hf : p.lo j ≤ p.hi i
    · have hh := mass_le (A := A) (B := p.B) (x := x) hf (Nat.le_refl j); omega
    · omega
  have h₂ := split_mass A p.B x hv' hv
  apply Nat.le_trans _ (mass_top A p.B _ _ x)
  omega

theorem strict {p : Span} {A : List Nat} {i j : Nat} (h : p.inner A i j < high A p.B i j) :
    ∃ x, mass A p.B i j x = high A p.B i j ∧
      (0 < p.block A x i ∨ 0 < p.block A x (j-1)) := by
  let x := topKey A (i*p.B) (j*p.B)
  have hx : mass A p.B i j x = high A p.B i j := rfl
  refine ⟨x,hx,?_⟩
  by_cases hl : p.block A x i = 0
  · right
    by_cases hr : p.block A x (j-1) = 0
    · have := missed (i := i) (j := j) (by omega : 0 < mass A p.B i j x) hl hr; omega
    · omega
  · left; omega

theorem raw_eq (p : Span) (A : List Nat) (a b : Nat) :
    p.z.raw A a b = min p.z.F (high A p.B (a*p.u) (b*p.u)) := by
  rw [Path.raw,p.step,← Nat.mul_assoc,← Nat.mul_assoc]; rfl

theorem reaches {p : Span} {A : List Nat} {a k f : Nat}
    (ht : 0 < f) (hh : f ≤ p.z.raw A a k)
    (hl : ∀ v < k, p.z.raw A a v < f) :
    a < k ∧ ∃ x, f ≤ mass A p.B (a*p.u) (k*p.u) x ∧ 0 < p.block A x (k*p.u-1) := by
  rw [raw_eq] at hh
  have hk : a < k := by
    by_cases ha : k ≤ a
    · rw [blank A _ (Nat.mul_le_mul_right p.u ha)] at hh; omega
    · omega
  have hp := hl (k-1) (by omega)
  rw [raw_eq] at hp
  let x := topKey A (a*p.u*p.B) (k*p.u*p.B)
  have hx : mass A p.B (a*p.u) (k*p.u) x = high A p.B (a*p.u) (k*p.u) := rfl
  refine ⟨hk,x,by omega,?_⟩
  have h₁ := mass_top A p.B (a*p.u) ((k-1)*p.u) x
  have h₂ := split_mass A p.B x (Nat.mul_le_mul_right p.u (by omega : a ≤ k-1))
    (Nat.mul_le_mul_right p.u (by omega : k-1 ≤ k))
  have he := p.end_at (k := k) (by omega)
  rw [block,he.1,he.2]; omega

end Span

end RangeMode.Ladder
