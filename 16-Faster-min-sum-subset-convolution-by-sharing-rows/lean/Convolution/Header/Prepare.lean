module

public import Convolution.Header.Sizes
public import Convolution.Peak.Witness

@[expose] public section
set_option autoImplicit false

/-! A program starts with only two flat arrays. It makes its own
dimension and precision header and retains the original arrays. -/

namespace MSSC.Header

def prepare := Program.pair dim (.pair (.seq maximum bitCount) (.atom .copy))

def cost (n b : Nat) := 512 * (n+b+2) * (2^n+1)

theorem runs {n b : Nat} {f g : List Int} (hf : f.length = 2^n)
    (hg : g.length = 2^n) (fu : ∀ v ∈ f, Int.natAbs v < 2^b)
    (gu : ∀ v ∈ g, Int.natAbs v < 2^b) :
    ∃ k ≤ b, (∀ v ∈ f, Int.natAbs v < 2^k) ∧ (∀ v ∈ g, Int.natAbs v < 2^k) ∧
      Time prepare (.pair (array f) (array g)) (arrays n k f g) (cost n b) := by
  have h : cap f g < 2^b := Nat.max_lt.mpr ⟨smaller fu,smaller gu⟩
  refine ⟨_,least h,fun v hv => ?_,fun v hv => ?_,?_⟩
  · exact Nat.lt_of_le_of_lt (Nat.le_trans (below hv) (Nat.le_max_left ..)) (valid _)
  · exact Nat.lt_of_le_of_lt (Nat.le_trans (below hv) (Nat.le_max_right ..)) (valid _)
  have c := Run.seq (computed hf hg fu gu) (counted h) (Nat.le_refl _)
  apply Run.pair (of_length hf) (Run.pair c (atOp _ .copy) (Nat.le_refl _))
  simp only [Meter.link,Instruction.charge,cost,Nat.mul_add,Nat.mul_one,Nat.add_mul,
    Nat.mul_assoc, Nat.mul_left_comm (2^n) 300,Nat.mul_comm (2^n) b]
  omega

/-- Reinsert the scan into a budget that already includes a run on
an instance with the computed bit bound k. Both inputs and outputs
also receive a separate sequential I/O allowance. -/
theorem charge (r : Nat → Nat) (lo : ∀ n, 2^n ≤ r n) (d : Nat) :
    ∃ e : Nat, ∀ n b k a : Nat, k ≤ b → a ≤ (n+k+2)^d*(r n+1) →
      cost n b+a+1+2*2^n*(n+b+2)^3 ≤ (n+b+2)^e*(r n+1) := by
  have p := (Poly.base (fun n : Nat => n)).add (.const 2)
  obtain ⟨i,hi⟩ := (Poly.const 512).mul p
  obtain ⟨e,he⟩ := Witness.chargeFor r lo i d 0
  refine ⟨e,?_⟩
  intro n b k a hk ha
  have hb := Nat.le_trans ha (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
    (show n+k+2 ≤ n+(n+b)+2 by omega) d))
  have hc : cost n b ≤ (n+b+2)^i*(2^n+1) := Nat.mul_le_mul_right _ (hi (n+b))
  have := he n b a hb
  omega

end MSSC.Header
