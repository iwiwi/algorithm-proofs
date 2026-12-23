module

public import Fast.RateBound

@[expose] public section
namespace Fast.Tab
open Inv

theorem Balanced.allTime {a : Inv.Scale} {q : Slice} (s : Balanced a q) :
    3200*a.N+(1500*a.N+countTime a q.field) ≤ 2^28*a.N*q.B*overhead a := by
  have h1 := s.allLevels
  have h2 := Nat.mul_le_mul_right a.N s.roundsBound
  have h3 := Nat.le_mul_of_pos_right a.N q.Bp
  have h4 := Nat.le_mul_of_pos_right (a.N*q.B) (overhead_pos a)
  change 3200*a.N+(1500*a.N+(260*a.N + rounds a q.field*
    ((180*a.N+q.L/q.h*(stageTime a q.field+60))+40))) ≤ _
  have h5 := Nat.le_mul_of_pos_right (rounds a q.field) a.npos
  linarith

def loss (H : ℕ) := min (512*(H.log2.sqrt+1)) (2097152*(H.log2.log2+1)^2)

def limit (n K : ℕ) := (n+1)^4*K^2*2^(loss (K.log2+1))

theorem square_overhead_pos (H : ℕ) : 1 ≤ (H.log2.log2+1)^2 := Nat.one_le_pow _ _ (by omega)

theorem to_limit {n K : ℕ} {t : ℕ} (a : Inv.Scale) (e : a.K=K)
    (ht : t ≤ (n+1)^4*K^2*2^128*(overhead a)^4) : t ≤ limit n K := by
  apply ht.trans
  rw [limit,overhead,e,← pow_mul, Nat.mul_assoc _ (2^128),← pow_add]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by decide)
  have := square_overhead_pos (K.log2+1)
  unfold loss
  omega

theorem highTime {a : Inv.Scale} {q : Slice} {n : ℕ} (s : Balanced a q) (hn : a.N ≤ 2*(n+1)) :
    (3200*a.N+(1500*a.N+countTime a q.field))^4*(a.K.log2+1) ≤ limit n a.K := by
  have he := secondary_le a
  rw [← s.heightEq] at he
  have hh : a.K.log2+1 ≤ 18*q.h := by have := q.hp; omega
  apply to_limit a rfl
  calc
    _ ≤ (2^28*a.N*q.B*overhead a)^4*(18*q.h) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left s.allTime _) hh
    _ ≤ (2^28*(2*(n+1))*q.B*overhead a)^4*(18*q.h) := by gcongr
    _ = (n+1)^4*(q.h*q.B^4)*(18*2^116)*overhead a^4 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by rw [sq]; exact s.lower)) (by decide))

theorem lowTime {a : Inv.Scale} {n : ℕ} (hl : height a < 64) (hn : a.N ≤ 2*(n+1)) :
    (3200*a.N+4400*(a.N*a.L))^4*(a.K.log2+1) ≤ limit n a.K := by
  have he := secondary_le a
  have hh : a.K.log2+1 ≤ 576 := by omega
  have hL : a.L^4 ≤ a.K^2 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul]
    exact Nat.pow_le_pow_left (by rw [sq]; exact a.sqle) _
  apply to_limit a rfl
  calc
    _ ≤ (7600*(a.N*a.L))^4*576 :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by have := Nat.le_mul_of_pos_right a.N a.lpos; omega) _) hh
    _ ≤ (7600*(2*(n+1)*a.L))^4*576 := by gcongr
    _ = (n+1)^4*a.L^4*(15200^4*576) := by ring
    _ ≤ (n+1)^4*a.K^2*2^128 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hL) (by decide)
    _ ≤ _ := Nat.le_mul_of_pos_right _ (Nat.pow_pos (overhead_pos _))

theorem wordTime (n : ℕ) :
    (3200*(scale n).N + budget (scale n))^4*((n.log2+1).log2+1) ≤ limit n (n.log2+1) := by
  unfold budget
  split
  · rename_i h; exact highTime (chosen_balanced h) (Inv.Scale.nbound n)
  rename_i h; exact lowTime (Nat.lt_of_not_ge h) (Inv.Scale.nbound n)

theorem time (n : ℕ) :
    (budget (scale n))^4*((n.log2+1).log2+1) ≤ limit n (n.log2+1) :=
  (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_add_left _ _) _)).trans (wordTime n)

end Fast.Tab
