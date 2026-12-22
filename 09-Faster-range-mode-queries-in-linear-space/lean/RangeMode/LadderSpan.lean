module

public import RangeMode.LadderPath

@[expose] public section

namespace RangeMode.Ladder
open Probe Packed Thin Digits Deep Fringe

def high (A : List Nat) (B i j : Nat) := peak A (i*B) (j*B)
def mass (A : List Nat) (B i j x : Nat) := freq A (i*B) (j*B) x

theorem mass_le {A : List Nat} {B i j u v x : Nat} (hi : i ≤ u) (hj : v ≤ j) :
    mass A B u v x ≤ mass A B i j x := by
  by_cases h : u ≤ v
  · have h₁ := Nat.mul_le_mul_right B hi
    have h₂ := Nat.mul_le_mul_right B hj
    have h₃ := Nat.mul_le_mul_right B h
    have := freq_add A x h₁ (Nat.le_trans h₃ h₂)
    have := freq_add A x h₃ h₂
    unfold mass; omega
  · have := Nat.mul_le_mul_right B (by omega : v ≤ u)
    simp [mass,freq,slice,Nat.sub_eq_zero_of_le this]

theorem high_le {A : List Nat} {B i j u v : Nat} (hi : i ≤ u) (hj : v ≤ j) :
    high A B u v ≤ high A B i j :=
  Nat.le_trans (Contour.peak_left A (Nat.mul_le_mul_right B hi) _) (peak_mono A _ (Nat.mul_le_mul_right B hj))

theorem split_mass (A : List Nat) (B x : Nat) {i j k : Nat} (h : i ≤ j) (e : j ≤ k) :
    mass A B i k x = mass A B i j x + mass A B j k x :=
  freq_add A x (Nat.mul_le_mul_right B h) (Nat.mul_le_mul_right B e)

theorem mass_top (A : List Nat) (B i j x : Nat) : mass A B i j x ≤ high A B i j :=
  upper _ _ _ _

theorem blank (A : List Nat) (B : Nat) {i j : Nat} (h : j ≤ i) : high A B i j = 0 :=
  empty_peak A (Nat.mul_le_mul_right _ h)

structure Span where
  B : Nat
  u : Nat
  Q : Nat
  z : Path
  hu : 0 < u
  eq : z.q*u = Q
  step : z.B = u*B

namespace Span

def lo (p : Span) (i : Nat) := i/p.u*p.u
def hi (p : Span) (i : Nat) := (i/p.u+1)*p.u
def block (p : Span) (A : List Nat) (x i : Nat) := mass A p.B (p.lo i) (p.hi i) x
def inner (p : Span) (A : List Nat) (i j : Nat) := high A p.B (p.hi i) (p.lo j)

theorem low (p : Span) (i : Nat) : p.lo i ≤ i := Nat.div_mul_le_self _ _
theorem up (p : Span) (i : Nat) : i < p.hi i :=
  (Nat.div_lt_iff_lt_mul p.hu).mp (Nat.lt_succ_self _)

theorem next (p : Span) (i : Nat) : p.hi i = p.lo i + p.u := Nat.succ_mul _ _

theorem covers {p : Span} {j : Nat} (hj : j < p.Q) : j/p.u < p.z.q :=
  (Nat.div_lt_iff_lt_mul p.hu).mpr (p.eq.symm ▸ hj)

theorem last {p : Span} {j : Nat} (hj : 0 < j) :
    p.lo (j-1) ≤ p.lo j ∧ j ≤ p.hi (j-1) := by
  have := p.up (j-1)
  exact ⟨Nat.mul_le_mul_right _ (Nat.div_le_div_right (by omega)),by omega⟩

theorem end_at (p : Span) {k : Nat} (hk : 0 < k) :
    p.lo (k*p.u-1) = (k-1)*p.u ∧ p.hi (k*p.u-1) = k*p.u := by
  have he : (k-1)*p.u+p.u = k*p.u := by rw [← Nat.succ_mul,show (k-1).succ = k by omega]
  have h := p.hu
  have ha : k-1 ≤ (k*p.u-1)/p.u := (Nat.le_div_iff_mul_le h).mpr (by omega)
  have hb : (k*p.u-1)/p.u < k := (Nat.div_lt_iff_lt_mul h).mpr (by omega)
  rw [next,lo,show (k*p.u-1)/p.u = k-1 by omega]
  exact ⟨rfl,he⟩

theorem bound (p : Span) (A : List Nat) (i j : Nat) :
    p.inner A i j ≤ high A p.B i j ∧
      high A p.B i j ≤ p.inner A i j + 2*(p.u*p.B) := by
  have hu := Nat.le_of_lt (p.up i)
  have hv := p.low j
  refine ⟨high_le hu hv,?_⟩
  have h₁ := Tiny.left_lip A (j*p.B) (Nat.mul_le_mul_right p.B hu)
  have h₂ := Tiny.right_lip A (p.hi i*p.B) (Nat.mul_le_mul_right p.B hv)
  have h₃ := Nat.mul_le_mul_right p.B
    (show p.hi i ≤ i+p.u by rw [p.next]; exact Nat.add_le_add_right (p.low i) _)
  have h₄ := Nat.mul_le_mul_right p.B
    (show j ≤ p.lo j+p.u by rw [← p.next]; exact Nat.le_of_lt (p.up j))
  rw [Nat.add_mul] at h₃ h₄
  unfold inner high; omega

end Span

end RangeMode.Ladder
