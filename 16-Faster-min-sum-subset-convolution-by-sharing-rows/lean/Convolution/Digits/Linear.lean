module

public import Convolution.Digits.Slack

@[expose] public section
set_option autoImplicit false

/-! A fixed finite schedule with quasilinear precision cost.
Only the exponents in the charge use the adjusted bases. -/

namespace MSSC

def linearWitness : Schedule := digitWitness Heavy.blockIndex

open Heavy in
theorem linear_correct :
    ∃ e : Nat,
    ∀ (n b : Nat) (f g : List Int), f.length = 2^n → g.length = 2^n →
      (∀ v ∈ f, Int.natAbs v < 2^b) → (∀ v ∈ g, Int.natAbs v < 2^b) →
    ∃ (h w : List Int) (a : Nat),
      Convolution n f g h ∧ LeastWitness n f g h w ∧
      Allowance (pace n) linearWitness (arrays n b f g) (.pair (array h) (array w)) a ∧
      (pace n+1)*a + 2*2^n*(n+b+2) ≤
        (n+bits (b+1)+2)^e*((b+1)*(280873500^n/100000000^n+1)) ∧
      32*a + 2*2^n*(n+b+2) ≤
        (n+bits (b+1)+2)^e*((b+1)*(257998900^n/100000000^n+1)) ∧
      (∀ fuel ≥ (pace n+1)*a, dispatch fuel linearWitness (arrays n b f g) =
        some (.pair (array h) (array w))) ∧
      ∀ y a', Allowance (pace n) linearWitness (arrays n b f g) y a' →
        y = .pair (array h) (array w) := by
  obtain ⟨d,hd⟩ := digit_witness_correct Heavy.blockIndex
  refine ⟨2*d+5,?_⟩
  intro n b f g hf hg fu gu
  obtain ⟨h,w,a,hc,hw,ha,ht,hs,hr,hu⟩ := hd n b f g hf hg fu gu
  have t := absorb d n b (by decide : 100000000 ≤ 280873497) (by decide : 280873497 ≤ 280873500) time_test
  have s := absorb d n b (by decide : 100000000 ≤ 257998897) (by decide : 257998897 ≤ 257998900) peak_test
  exact ⟨h,w,a,hc,hw,ha,Nat.le_trans ht t,Nat.le_trans hs s,hr,hu⟩

end MSSC
