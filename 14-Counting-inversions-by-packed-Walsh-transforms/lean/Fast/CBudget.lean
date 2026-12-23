module

public import Fast.CReduce
public import Fast.Budgets

@[expose] public section
namespace Fast.Cascade
open Mat

def allowance (a : ℕ) := 2^(a/2)
def copies (a : ℕ) := 2^(a.log2+1)
def symbols (a : ℕ) := 2^(a/8)
def waves (a c : ℕ) := 2^(512*(a.log2+1))*(c+2^(8*a))

variable {a m r v c t p u : ℕ}

theorem log_half (h : 2 ≤ a) : (a/2).log2+1 ≤ a.log2 := by
  apply (Nat.le_log2 (by omega : a ≠ 0)).mpr
  rw [pow_succ]
  exact (Nat.mul_le_mul_right 2 (Nat.log2_self_le (by omega : a/2 ≠ 0))).trans (by omega)

theorem copies_step (h : 2 ≤ a) : 2*copies (a/2) ≤ copies a := by
  rw [copies,copies,mul_comm,← pow_succ]
  exact Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (log_half h))

theorem letters_small (h : 256 ≤ a) : 31*symbols a+2 ≤ 2^(a/8+5) := by
  have hp : 0 < symbols a := Nat.pow_pos (by decide)
  rw [pow_add]
  change 31*symbols a+2 ≤ symbols a*32
  have hx : 2 ≤ symbols a := Nat.le_self_pow (by omega) _
  omega

theorem extra (h : 256 ≤ a) :
    allowance (a/2)+(31*symbols a+1) ≤ allowance a ∧
    allowance (a/2)+31*(a/8) ≤ allowance a := by
  have ho : 31*symbols a+1 ≤ 2^(a/2/2) :=
    (Nat.le_succ _).trans ((letters_small h).trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have hu : a/8 < symbols a := Nat.lt_two_pow_self
  have he : 2^(a/2/2) * 2 ≤ 2^(a/2) := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  unfold allowance
  omega

theorem route_fit (h : 256 ≤ a) (hm : m ≤ 2^a) :
    m * (31*symbols a+1)^(31/2) * (31*symbols a+2) ≤ symbols a^31 := by
  have e : 31*symbols a+1 ≤ 2^(a/8+5) := (Nat.le_succ _).trans (letters_small h)
  apply (Nat.mul_le_mul (Nat.mul_le_mul hm (Nat.pow_le_pow_left e _)) (letters_small h)).trans
  rw [symbols,← pow_mul,← pow_mul,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem route_small (h : 256 ≤ a) (hm : m ≤ 2^a) :
    m*(31*symbols a+1)^15 ≤ 2^(8*a) ∧ m*symbols a^31 ≤ 2^(8*a) := by
  have e : 31*symbols a+1 ≤ 2^(a/8+5) := (Nat.le_succ _).trans (letters_small h)
  constructor
  · apply (Nat.mul_le_mul hm (Nat.pow_le_pow_left e _)).trans
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply (Nat.mul_le_mul_right _ hm).trans
  rw [symbols,← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem wave_price (hu : 1 ≤ u) (hx : c ≤ u) (hp : p ≤ u) (hm : m ≤ u)
    (hr : m*r ≤ u) (hv : m*v ≤ u) :
    reduceCost 31 m v r t c p ≤ (t+1)*2^200*u := by
  have h1 : localCost 31 p (c+m*v+1) ≤ 2^199*u := by
    unfold localCost
    omega
  have h2 := Nat.mul_le_mul_left t h1
  have h3 : t ≤ t*u := Nat.le_mul_of_pos_right _ hu
  unfold reduceCost
  rw [Nat.mul_assoc 3 m,Nat.mul_add m r,Nat.mul_one,Nat.succ_mul t,
    Nat.add_mul (t*2^200),mul_right_comm t]
  rw [mul_left_comm] at h2
  omega

theorem wave_step (h : 256 ≤ a) (hm : m ≤ 2^a) (c : ℕ) :
    reduceCost 31 m (symbols a^31) ((31*symbols a+1)^(31/2)) (2^31)
      c (waves (a/2) c) ≤ waves a c := by
  let u := 2^(512*((a/2).log2+1))*(c+2^(8*a))
  have he : c+2^(8*a) ≤ u := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  have h1 : 2^(8*a) ≤ u := by omega
  have h2 : waves (a/2) c ≤ u := Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) (by omega)) _)
  have hr := route_small h hm
  apply (wave_price (by have := Nat.pow_pos (n:=8*a) (by decide : 0 < 2); omega)
    (show c ≤ u by omega) h2
    ((hm.trans (Nat.pow_le_pow_right (by decide) (show a ≤ 8*a by omega))).trans h1)
    (hr.1.trans h1) (hr.2.trans h1)).trans
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (show (2:ℕ)^31+1 ≤ 2^32 by decide))).trans
  unfold u waves
  rw [← mul_assoc,← pow_add,← pow_add]
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_right (by decide)
  have e := log_half (by omega : 2 ≤ a)
  linarith only [e]

theorem wave_base (h : a < 256) (hm : m ≤ 2^a) (c : ℕ) :
    m*(c+2)+1 ≤ waves a c := by
  have hp : 256+2 ≤ 512*(a.log2+1) := by omega
  have hk : 1 ≤ 2^(8*a) := Nat.one_le_pow _ _ (by decide)
  have hl := hm.trans (Nat.pow_le_pow_right (by decide : 0 < 2) h.le)
  apply (Nat.le_trans _ (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) hp)
    (Nat.add_le_add_left hk c)))
  apply (Nat.add_le_add_right (Nat.mul_le_mul_right _ hl) _).trans
  omega

end Fast.Cascade
