module

public import Fast.VProgram
public import Fast.Time

@[expose] public section
namespace Fast.Vec
open Inv Inv.RAM Fast.Tab

variable {a : Inv.Scale} {q : Slice} {n : ℕ}

theorem four (q : Slice) : 4*spanBits q=q.L := by
  have he : 4 ∣ q.s := Nat.pow_dvd_pow 2 (show 2 ≤ q.h by have := q.high; omega)
  exact Nat.mul_div_cancel' (dvd_mul_of_dvd_left he _)

theorem rounds_bound (s : Balanced a q) :
    rounds a q.field ≤ Tab.rounds a q.field*4 := by
  apply chunks_le s.fits.upper_pos (span_pos q)
  rw [mul_assoc,four]
  exact chunks_enough _ q.Lp

theorem level_bound (a : Inv.Scale) (q : Modulus) :
    levelCost a q + 60 ≤ 2*(stageTime a q+60) := by
  unfold levelCost stageTime
  have he := Nat.mul_le_mul_left (a.N/q.M)
    (show 3400*q.s+800*q.gates ≤ 2*(3000*q.s+800*q.gates) by omega)
  rw [Nat.mul_left_comm _ 2] at he
  omega

theorem combined_bound (s : Balanced a q) :
    3200*a.N+(1800*a.N+countTime a q.field) ≤ 2^32*a.N*q.B*overhead a := by
  have h1 := Nat.mul_le_mul_right a.N ((rounds_bound s).trans
    (Nat.mul_le_mul_right 4 s.roundsBound))
  have h2 := Nat.mul_le_mul (Nat.mul_le_mul_right (q.L/q.h) (rounds_bound s))
    (level_bound a q.field)
  have h3 := s.allLevels
  have h4 := Nat.le_mul_of_pos_right a.N q.Bp
  have h5 := Nat.le_mul_of_pos_right (a.N*q.B) (overhead_pos a)
  have h6 := Nat.mul_le_mul_right a.N (q.hs.le.trans (row_room q))
  have h7 := Nat.le_mul_of_pos_right (rounds a q.field) a.npos
  change 3200*a.N+(1800*a.N+(100*a.N+960*q.h*a.N + rounds a q.field*
    (300*a.N+q.L/q.h*(levelCost a q.field+60)+320*a.N+40))) ≤ _
  linarith

theorem fast_time (s : Balanced a q) (hn : a.N ≤ 2*(n+1)) :
    (3200*a.N+(1800*a.N+countTime a q.field))^4*(a.K.log2+1) ≤ limit n a.K := by
  have he := secondary_le a
  have h' := height_secondary a
  rw [← s.heightEq] at he h'
  have hh : a.K.log2+1 ≤ 18*q.h := by have := q.hp; omega
  have hj : 1 ≤ (a.K.log2+1).log2.sqrt := by
    have hj : 1 ≤ (a.K.log2+1).log2 :=
      (Nat.le_log2 (by omega)).mpr (by have := s.high; omega)
    exact Nat.le_sqrt.mpr hj
  calc
    _ ≤ (2^32*a.N*q.B*overhead a)^4*(18*q.h) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (combined_bound s) _) hh
    _ ≤ (2^32*(2*(n+1))*q.B*overhead a)^4*(18*q.h) := by gcongr
    _ = (n+1)^4*(q.h*q.B^4)*(18*2^132)*overhead a^4 := by ring
    _ ≤ (n+1)^4*a.K^2*2^144*overhead a^4 := Nat.mul_le_mul_right _
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by rw [sq]; exact s.lower)) (by decide))
    _ ≤ _ := by
      rw [limit,overhead,← pow_mul, Nat.mul_assoc _ (2^144),← pow_add]
      unfold loss
      have := square_overhead_pos (a.K.log2+1)
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

theorem slow_time (hl : height a < 64) (hn : a.N ≤ 2*(n+1)) :
    (3200*a.N+700*a.K*a.N)^4*(a.K.log2+1) ≤ limit n a.K := by
  have he := secondary_le a
  have hh : a.K.log2+1 ≤ 576 := by omega
  have hk : a.K^2 ≤ 2^((a.K.log2+1)*2) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left a.K.lt_log2_self.le _
  have hj : (a.K.log2+1)*2+70 ≤ 512*((a.K.log2+1).log2.sqrt+1) := by
    by_cases h : a.K.log2+1 < 128
    · omega
    have hj : 2*2 ≤ (a.K.log2+1).log2 :=
      (Nat.le_log2 (by omega)).mpr (by norm_num; omega)
    have := Nat.le_sqrt.mpr hj
    omega
  calc
    _ ≤ (3900*a.K*a.N)^4*576 :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by
        have := Nat.le_mul_of_pos_left a.N a.pos
        rw [mul_assoc 700,mul_assoc 3900]
        omega) _) hh
    _ ≤ (3900*a.K*(2*(n+1)))^4*576 := by gcongr
    _ = (n+1)^4*a.K^2*(a.K^2*(7800^4*576)) := by ring
    _ ≤ (n+1)^4*a.K^2*(2^((a.K.log2+1)*2)*2^70) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hk (by decide))
    _ ≤ _ := by
      rw [limit,← pow_add]
      unfold loss
      have := square_overhead_pos (a.K.log2+1)
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

theorem time (n : ℕ) :
    (3200*(scale n).N+budget (scale n))^4*((n.log2+1).log2+1) ≤ limit n (n.log2+1) := by
  unfold budget
  split
  · rename_i h; exact fast_time (chosen_balanced h) (Inv.Scale.nbound n)
  rename_i h; exact slow_time (Nat.lt_of_not_ge h) (Inv.Scale.nbound n)

end Fast.Vec
