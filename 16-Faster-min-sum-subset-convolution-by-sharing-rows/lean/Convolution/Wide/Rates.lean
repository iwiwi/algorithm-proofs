module

public import Convolution.Wide.Filter
public import Convolution.Peak.Solve

@[expose] public section
set_option autoImplicit false

/-!
## Charging long operands

Here the polynomial factor depends only on the dimension. The two
regimes meet at b = 2^floor(n/6).
-/

namespace MSSC
variable {I : Type} {n a b c d : I → Nat}

theorem Within.scale_positive (h : Within n a b) (hp : ∀ i, 0 < b i) :
    ∃ e, ∀ i, a i ≤ (n i+2)^e * b i := by
  obtain ⟨e,he⟩ := h
  refine ⟨e+1,fun i => Nat.le_trans (he i) ?_⟩
  rw [Nat.pow_succ,Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  have := hp i
  rw [Nat.add_mul]; omega

theorem Within.product (h : Within n a b) (g : Within n c d)
    (hp : ∀ i, 0 < b i) (hq : ∀ i, 0 < d i) :
    Within n (fun i => a i * c i) (fun i => b i * d i) := by
  obtain ⟨u,f⟩ := h.scale_positive hp
  obtain ⟨v,g⟩ := g.scale_positive hq
  refine ⟨u+v,fun i => Nat.le_trans (Nat.mul_le_mul (f i) (g i)) ?_⟩
  rw [Nat.pow_add,Nat.mul_mul_mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.le_succ _)

theorem Within.squared (h : Within n a b) (hp : ∀ i, 0 < b i) :
    Within n (fun i => (a i)^2) (fun i => (b i)^2) := by
  simp only [Nat.pow_two]
  exact h.product h hp hp

namespace Wide

def narrow (n b : Nat) := decide (16 < n) && decide (b < 2^(n/6))

def allowance (x : Input) := (x.b+1)^2 * peakRate x.n

theorem shelf {n b : Nat} (h : narrow n b = true) :
    2^n * (b+1)^2 ≤ peakRate n := by
  have hb := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
  let j := n/6
  have hx : b+1 ≤ 2^j := hb
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx 2))
  apply (Nat.le_div_iff_mul_le (by exact Nat.pow_pos (by decide))).mpr
  have step : 2^8 * 100000000^6 ≤ 257998897^6 := by decide
  have n' : n = 6*j + n%6 := by unfold j; omega
  have lhs : 2^n * (2^j)^2 * 100000000^n =
      (2^8 * 100000000^6)^j * (2*100000000)^(n%6) := by
    rw [Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul,
      Nat.mul_mul_mul_comm (2^(8*j)),← Nat.pow_add,← Nat.pow_add,
      ← Nat.pow_add,← n',show n+j*2 = 8*j+n%6 by omega]
  rw [lhs]
  exact Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left step j)
    (Nat.pow_le_pow_left (show 2*100000000 ≤ 257998897 by decide) (n%6)))
    (by rw [← Nat.pow_mul,← Nat.pow_add,← n']; exact Nat.le_refl _)

end Wide
end MSSC
