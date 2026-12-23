module

public import Fast.Time

@[expose] public section
namespace Fast.Tab

def excess (H : ℕ) := 2^(512*(H.log2.sqrt+1))
def reach (q d c : ℕ) := 1+d+c*q+512*q

/-- A sufficient starting length for the integer little-o estimate.
This threshold is only in the proof. It is never a machine parameter. -/
def starting (q d c : ℕ) := 2^(2^(2^((2*reach q d c)*(2*reach q d c))))

variable {n K H q d c t : ℕ}

theorem high_logs (hn : starting q d c ≤ n) (e : K=n.log2+1) (f : H=K.log2+1) :
    2*reach q d c ≤ H.log2.sqrt := by
  have hp : 0 < n := (Nat.pow_pos (by decide)).trans_le hn
  have hk : 0 < K := by omega
  have hh : 0 < H := by omega
  apply Nat.le_sqrt.mpr
  apply (Nat.le_log2 hh.ne').mpr
  rw [f]
  apply le_trans _ (Nat.le_succ _)
  apply (Nat.le_log2 hk.ne').mpr
  rw [e]
  apply le_trans _ (Nat.le_succ _)
  exact (Nat.le_log2 hp.ne').mpr hn

theorem absorb (hh : 0 < H) (h : 2*reach q d c ≤ H.log2.sqrt) :
    d * (c*excess H)^q ≤ H := by
  let z := H.log2.sqrt
  let b := reach q d c
  have hz : 1 ≤ z := by
    have : 1 ≤ b := by unfold b reach; omega
    change 2*b ≤ z at h
    omega
  have hs : d+(c+512*(z+1))*q ≤ H.log2 := by
    calc
      _ ≤ b*(z+1) := by
        unfold b reach
        nlinarith [Nat.zero_le (d*z),Nat.zero_le (c*q*z)]
      _ ≤ b*(2*z) := Nat.mul_le_mul_left _ (by omega)
      _ = 2*b*z := by ring
      _ ≤ z*z := Nat.mul_le_mul_right _ h
      _ ≤ _ := Nat.sqrt_le _
  calc
    _ ≤ 2^d * (2^c*excess H)^q := Nat.mul_le_mul Nat.lt_two_pow_self.le
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le) _)
    _ = 2^(d+(c+512*(z+1))*q) := by
      rw [excess,← pow_add,← pow_mul,← pow_add]
    _ ≤ 2^H.log2 := Nat.pow_le_pow_right (by decide) hs
    _ ≤ _ := Nat.log2_self_le hh.ne'

theorem fixed_loss (hn : starting q d c ≤ n) (e : K=n.log2+1) (f : H=K.log2+1)
    (ht : t^4*H ≤ c*((n+1)^4*K^2*excess H)) :
    d*t^(4*q)*H^q ≤ (n+1)^(4*q)*K^(2*q)*H := by
  have hl := absorb (by rw [f]; omega) (high_logs hn e f)
  calc
    _ = d*(t^4*H)^q := by rw [pow_mul,mul_pow,mul_assoc]
    _ ≤ d*(c*((n+1)^4*K^2*excess H))^q := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _)
    _ = (n+1)^(4*q)*K^(2*q)*(d*(c*excess H)^q) := by
      rw [pow_mul,pow_mul]
      simp only [mul_pow]
      ring
    _ ≤ _ := Nat.mul_le_mul_left _ hl

end Fast.Tab
