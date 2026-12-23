module

public import Convolution.Digits.Schedule

@[expose] public section
set_option autoImplicit false

/-! The packed problem has n+b magnitude bits. We measure that width
directly to include the position of the least witness. -/

namespace MSSC.Heavy

def meter (n b : Nat) := n+bits (n+b+1)
def reserve (j n b : Nat) := weight j n (n+b) * (peakRate n+1)

theorem expand (j n b : Nat) :
    weight j n (n+b)*peakRate n+1 ≤ reserve j n b := by
  rw [reserve,Nat.mul_succ]
  exact Nat.add_le_add_left (weight_pos ..) _

theorem paid (j n b : Nat) :
    2^n * (n+b+1) ≤ weight j n (n+b)*peakRate n := by
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul (one ..) (cube_peak n)

theorem scans (j n b : Nat) : Wide.scanBudget n b+1 ≤ reserve j n b :=
  Nat.le_trans (Nat.add_le_add_right (Nat.le_trans (Nat.mul_le_mul_left _
    (Nat.add_le_add_right (Nat.le_add_left b n) 1)) (paid j n b)) _) (expand ..)

theorem external (j n b : Nat) : 2*2^n*(n+b+2) ≤ 4*reserve j n b := by
  have t := Nat.le_trans (paid j n b) (Nat.le_trans (Nat.le_succ _) (expand ..))
  have e := Nat.mul_le_mul_left (2^n) (show n+b+2 ≤ 2*(n+b+1) by omega)
  rw [Nat.mul_left_comm] at e
  rw [Nat.mul_assoc]
  omega

theorem combined (j a c d : Nat) :
    ∃ e, ∀ n b t : Nat, t ≤ (meter n b+2)^c * (weight j n (n+b)*peakRate n+1) →
    ((n+2)^a*(Wide.scanBudget n b+1) + (2+t+1) + 1 + (n+2)^d*(Wide.scanBudget n b+1) + 1)
      + 2*2^n*(n+b+2) ≤ (meter n b+2)^e * reserve j n b := by
  let k := (Poly.base (fun i : Nat => i)).add (.const 2)
  obtain ⟨e,he⟩ := (((k.pow a).add (k.pow c)).add (k.pow d)).add (.const 9)
  refine ⟨e,?_⟩
  intro n b t ht
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (he (meter n b)))
  simp only [Nat.add_mul]
  have hp : 0 < reserve j n b := Nat.lt_of_lt_of_le (Nat.succ_pos _) (expand ..)
  have hm : n+2 ≤ meter n b+2 := Nat.add_le_add_right (Nat.le_add_right ..) _
  have ha := Nat.mul_le_mul (Nat.pow_le_pow_left hm a) (scans j n b)
  have hd := Nat.mul_le_mul (Nat.pow_le_pow_left hm d) (scans j n b)
  have hc := Nat.le_trans ht (Nat.mul_le_mul_left _ (expand ..))
  have hi := external j n b
  omega

theorem translate (j d : Nat) :
    ∃ e : Nat, ∀ n b a io, a+io ≤ (meter n b+2)^d*reserve j n b →
      (pace n+1)*a+io ≤ (meter n b+2)^e*(weight j n (n+b)*(rate n+1)) ∧
      32*a+io ≤ (meter n b+2)^e*(weight j n (n+b)*(peakRate n+1)) := by
  refine ⟨d+5,?_⟩
  intro n b a io ha
  have hc : 32 ≤ (meter n b+2)^5 := Nat.pow_le_pow_left (by omega : 2 ≤ meter n b+2) 5
  rw [Nat.pow_add]
  constructor
  · apply Nat.le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left io (Nat.succ_pos _)) _)
    rw [← Nat.mul_add]
    apply Nat.le_trans (Nat.mul_le_mul_left _ ha)
    unfold reserve
    rw [Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_left_comm (pace n+1),
      Nat.mul_left_comm ((meter n b+2)^5)]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_trans (pace_upper n)
      (Nat.mul_le_mul (by omega) (Nat.le_succ _))))
  · rw [Nat.mul_right_comm]
    exact Nat.le_trans (by omega : 32*a+io ≤ 32*((meter n b+2)^d*reserve j n b))
      (Nat.le_trans (Nat.mul_le_mul_right _ hc) (Nat.le_of_eq (Nat.mul_comm ..)))

end MSSC.Heavy
