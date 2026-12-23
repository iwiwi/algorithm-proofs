module
public import Two.Frontier.Accrue

@[expose] public section
namespace Two

/-- The common base is large enough for both tree heights and fixed coefficients. -/
def Large (H : Nat) := 100000000 ≤ H

/-- The first index pays only for numerical coefficients. The second
one counts actual powers of the logarithmic parameter. -/
def amp (H c d n : Nat) := 100000000^c * H^d * n

variable {H c d i j e f m n l r : Nat}

theorem Large.two (h : Large H) : 2 ≤ H := Nat.le_trans (by decide) h
theorem Large.pos (h : Large H) : 0 < H := Nat.le_trans (by decide) h

theorem amp_succ (H c d n : Nat) : amp H (c+1) d n = 100000000 * amp H c d n := by
  rw [amp,amp,Nat.pow_succ]
  ac_rfl

theorem amp_more (H c d n : Nat) : amp H c (d+1) n = H * amp H c d n := by
  rw [amp,amp,Nat.pow_succ]
  ac_rfl

theorem amp_add (H c d n m : Nat) : amp H c d (n+m) = amp H c d n+amp H c d m :=
  Nat.mul_add ..

theorem amp_stack (H c d i j n : Nat) :
    amp H (c+i) (d+j) n = amp H i j (amp H c d n) := by
  rw [amp,amp,amp,Nat.pow_add,Nat.pow_add]
  ac_rfl

theorem amp_mono (H c d : Nat) (h : m ≤ n) : amp H c d m ≤ amp H c d n :=
  Nat.mul_le_mul_left _ h

theorem amp_sum (H c d : Nat) (a : l+r ≤ n) : amp H c d l+amp H c d r ≤ amp H c d n :=
  (amp_add ..).symm ▸ amp_mono H c d a

theorem Large.raise (h : Large H) (a : i ≤ j) (b : e ≤ f) (n : Nat) : amp H i e n ≤ amp H j f n :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) a)
    (Nat.pow_le_pow_right h.pos b))

theorem Large.boost (_h : Large H) (c d n : Nat) :
    100000000*amp H c d n ≤ amp H (c+1) d n := Nat.le_of_eq (amp_succ ..).symm

theorem Large.boostUp (h : Large H) (c d n : Nat) :
    100000000*amp H c d n ≤ amp H (c+1) (d+1) n :=
  Nat.le_trans (h.boost ..) (h.raise (Nat.le_refl _) (Nat.le_succ _) _)

theorem amp_hm (g : i ≤ H) (c d n : Nat) :
    i*amp H c d n ≤ amp H (c+1) (d+1) n := by
  rw [amp_succ,amp_more]
  exact Nat.le_trans (Nat.mul_le_mul_right _ g) (Nat.le_mul_of_pos_left _ (by decide))

theorem Large.minAmp (h : Large H) (c d n : Nat) : n ≤ amp H c d n := by
  simpa only [amp,Nat.pow_zero,Nat.one_mul] using h.raise (Nat.zero_le c) (Nat.zero_le d) n

theorem Large.one (h : Large H) (c d : Nat) (a : 0 < n) : 1 ≤ amp H c d n :=
  Nat.le_trans a (h.minAmp ..)

theorem amp_scale (H i n c d : Nat) : i * amp H c d n = amp H c d (i*n) :=
  Nat.mul_left_comm ..

theorem amp_move (H c d : Nat) (a : m ≤ amp H i j n) : amp H c d m ≤ amp H (i+c) (j+d) n := by
  rw [amp_stack]; exact amp_mono H c d a

theorem amp_dist (H i c d : Nat) (a : l+r ≤ n) :
    i*amp H c d l+i*amp H c d r ≤ i*amp H c d n := by
  rw [←Nat.mul_add]; exact Nat.mul_le_mul_left i (amp_sum H c d a)

theorem amp_pos (h : Large H) (i c d : Nat) (a : 0 < n) :
    i+1 ≤ (i+1)*amp H c d n := Nat.le_mul_of_pos_right _ (h.one _ _ a)

theorem amp_inc (H i c d n : Nat) : (i+1)*amp H c d n = i*amp H c d n + amp H c d n :=
  Nat.succ_mul ..

theorem amp_right (H i c d n : Nat) : amp H c d n ≤ (i+1)*amp H c d n :=
  Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

end Two
