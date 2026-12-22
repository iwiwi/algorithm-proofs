module

public import RangeMode.Time

@[expose] public section

/-! Rational exponents without real-analysis axioms. K is the denominator
and a the numerator of the space exponent saving. -/
namespace RangeMode

theorem square_exponential (j : Nat) (hj : 4 ≤ j) : j*j ≤ 2^j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : 4 ≤ j
    · have hi := ih h
      have hm := Nat.mul_le_mul_right j (by omega : 3 ≤ j)
      rw [Nat.pow_succ, Nat.succ_mul, Nat.mul_succ]
      omega
    · have he : j = 3 := by omega
      subst j; decide

/-- If L is sufficiently large compared with fixed coefficients, then
the log of the polynomial is at most L/M. -/
theorem absorb_log {a b M L : Nat} (hm : 0 < M)
    (hl : 2^(M*(a+2*b)+4) ≤ L+1) :
    2^a * (L+1)^b ≤ 2^(L/M) := by
  let j := (L+1).log2
  have hj : M*(a+2*b)+4 ≤ j := (Nat.le_log2 (by omega)).mpr hl
  have hs : j*j ≤ L+1 :=
    Nat.le_trans (square_exponential j (by omega)) (Nat.log2_self_le (by omega))
  have hx : a + (j+1)*b ≤ (a+2*b)*j := by
    have ha := Nat.le_mul_of_pos_right a (by omega : 0 < j)
    have hb := Nat.mul_le_mul_right b (by omega : j+1 ≤ 2*j)
    rw [Nat.add_mul a (2*b), Nat.mul_assoc 2, Nat.mul_comm b j, ← Nat.mul_assoc]
    omega
  have he : a + (j+1)*b ≤ L/M := by
    rw [Nat.le_div_iff_mul_le hm, Nat.mul_comm]
    have hy := Nat.mul_le_mul_left M hx
    rw [← Nat.mul_assoc] at hy
    have hh := Nat.mul_le_mul_right j hj
    rw [Nat.add_mul] at hh
    omega
  have hb : L+1 ≤ 2^(j+1) := Nat.le_of_lt Nat.lt_log2_self
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb b))
  rw [← Nat.pow_mul, ← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) he

namespace Plan

def cutoff (M u : Nat) := 2^(2^(M*(9*(2*u)+2*(3*(2*u)))+4))

theorem large {n u M : Nat} (hu : 0 < u) (hm : 0 < M) (hn : cutoff M u ≤ n) :
    let L := n.log2+1
    0 < n ∧ L+1 ≤ 2^(L/M) ∧ (320*(L+1)^3)^(2*u) ≤ 2^(L/M) := by
  let L := n.log2 + 1
  have hn' : 0 < n := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) hn
  unfold cutoff at hn
  have hh := (Nat.le_log2 (Nat.ne_of_gt hn')).mpr hn
  have hg := absorb_log (a := 9*(2*u)) (b := 3*(2*u)) (L := L)
    hm (by unfold L; omega)
  have hp : (320*(L+1)^3)^(2*u) ≤ 2^(L/M) := by
    rw [Nat.mul_pow, ← Nat.pow_mul]
    apply Nat.le_trans _ hg
    rw [Nat.pow_mul 2]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 320 ≤ 2^9) _)
  refine ⟨hn', ?_, hp⟩
  have h1 : L+1 ≤ 320*(L+1)^3 := Nat.le_trans (Nat.le_self_pow (by decide) _)
    (Nat.le_mul_of_pos_left _ (by decide))
  exact Nat.le_trans (Nat.le_trans h1 (Nat.le_self_pow (by omega : 2*u ≠ 0) _)) hp

def choosePlan (n H a K : Nat) (hp : 0 < H) : Plan :=
  ⟨n.log2+1,H,(a*(n.log2+1))/(K*H),hp⟩

theorem choice_bounds {n H a K : Nat} (hp : 0 < H) (ha : 0 < a) (hK : 0 < K) :
    let p := choosePlan n H a K hp
    p.b*K ≤ a*p.L ∧ a*p.L ≤ (H+p.b)*K ∧ p.L/(K*H) ≤ p.b := by
  let p := choosePlan n H a K hp
  have hd : K*H*p.s ≤ a*p.L := Nat.mul_div_le _ _
  have he : a*p.L = K*H*p.s + (a*p.L)%(K*H) := (Nat.div_add_mod _ _).symm
  have hr := Nat.mod_lt (a*p.L) (Nat.mul_pos hK hp)
  have hsmall : p.L/(K*H) ≤ p.s := Nat.div_le_div_right (Nat.le_mul_of_pos_left _ ha)
  refine ⟨?_, ?_, Nat.le_trans hsmall p.b_lower⟩
  · change H*p.s*K ≤ a*p.L
    rwa [Nat.mul_comm _ K, ← Nat.mul_assoc]
  · change a*p.L ≤ (H+H*p.s)*K
    rw [Nat.mul_comm _ K, Nat.mul_add, ← Nat.mul_assoc]
    omega

theorem geometric {n H a K : Nat} (hp : 0 < H) (ha : 0 < a)
    (hk : 100 * (2^(16*H+3)) * a ≤ K) :
    let p := choosePlan n H a K hp
    0 < K ∧ p.ThinEnough ∧ p.d^K ≤ p.N^a ∧ p.N^a ≤ (2^H * p.d)^K := by
  let p := choosePlan n H a K hp
  have hK : 0 < K := Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos
      (by decide : 0 < 100) (Nat.pow_pos (by decide))) ha) hk
  obtain ⟨hi,hj,_⟩ := choice_bounds (n := n) hp ha hK
  refine ⟨hK, ?_, ?_, ?_⟩
  · apply Nat.le_of_mul_le_mul_left _ ha
    change a * (100*p.k*p.b) ≤ a*p.L
    calc
      _ = p.b*(100*p.k*a) := by grind
      _ ≤ p.b*K := Nat.mul_le_mul_left _ hk
      _ ≤ _ := hi
  · change (2^p.b)^K ≤ (2^p.L)^a
    rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm p.L]
    exact Nat.pow_le_pow_right (by decide) hi
  · change (2^p.L)^a ≤ (2^H * 2^p.b)^K
    rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_mul, Nat.mul_comm p.L]
    exact Nat.pow_le_pow_right (by decide) hj

end Plan
end RangeMode
