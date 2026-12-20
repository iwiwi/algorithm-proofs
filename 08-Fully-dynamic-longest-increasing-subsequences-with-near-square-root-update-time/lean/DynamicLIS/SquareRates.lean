module

public import DynamicLIS.SquarePolynomial

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace DynamicLIS.Square.Dual
open Machine

variable {K : Type} {x y z v p q : Value K} {h g : Heap K} {a c : Code}
  {i j k m n W t u b : Nat} {ed : Edit K} {ws xs ys part : List K} {A : K}
  {f d r w : Ref K} {last : Bool}

theorem log_pos (n : Nat) : 0<logFactor n := Nat.succ_pos _

theorem weighted_le (a c d L : Nat) (hl : 0<L) :
    a + c*L + d*L^2 ≤ (a+c+d)*L^2 := by
  have he : L≤L^2 := by
    rw [Nat.pow_two]
    simpa using Nat.mul_le_mul_left L hl
  have h₁ := Nat.mul_le_mul_left a (Nat.le_trans hl he)
  have h₂ := Nat.mul_le_mul_left c he
  rw [Nat.add_mul,Nat.add_mul]
  rw [Nat.mul_one] at h₁
  omega

theorem allowance_le (hb : 0<b) :
    allowance b ≤ 6815801*(depth b)^2*b := by
  rw [allowance_poly]
  have hl : 0<depth b := log_pos _
  have hc := weighted_le 32860 309309 1335492 _ hl
  have hd := Nat.mul_le_mul_right b (weighted_le 68756 828400 4240984 _ hl)
  have he := Nat.mul_le_mul_left ((32860+309309+1335492)*(depth b)^2) hb
  rw [Nat.mul_one] at he
  simp only [Nat.mul_assoc] at hd he ⊢
  omega

theorem preparation_le (hb : 0<b) :
    preparation b ≤ 338654*(depth b)^2*b*b := by
  rw [preparation_poly]
  have hl : 0<depth b := log_pos _
  have hw : 0<(depth b)^2 := Nat.pow_pos hl
  have hm := Nat.mul_pos (Nat.mul_pos hw hb) hb
  have hh := Nat.mul_le_mul_left ((depth b)^2*b) hb
  rw [Nat.mul_one] at hh
  have hc := Nat.mul_le_mul_right b (weighted_le 3500 29477 136340 _ hl)
  have hd := Nat.mul_le_mul_right b (Nat.mul_le_mul_right b (weighted_le 3394 29477 136340 _ hl))
  simp only [Nat.mul_assoc] at hc hd hh hm ⊢
  omega

theorem generation_le (hb : 0<b) :
    generation b ≤ 7154455*(depth b)^2*b*b := by
  have h := Nat.mul_le_mul_right b (allowance_le hb)
  rw [Nat.mul_comm (allowance b) b] at h
  unfold generation
  have hp := preparation_le hb
  simp only [Nat.mul_assoc] at h hp ⊢
  omega

theorem Scale.word (hs : Scale n b) : limit b≤256*(n+1) := by
  have hb := hs.pos
  have he : b+1≤2*b := by omega
  have hk := Nat.mul_le_mul he he
  have hn := hs.upper
  rw [show 2*b*(2*b)=4*(b*b) by grind] at hk
  unfold limit
  rw [Nat.pow_two]
  omega

theorem Scale.log (hs : Scale n b) : depth b≤10*logFactor n := by
  have hw := hs.word
  have hn : n+1<2^logFactor n := Nat.lt_log2_self
  have hp : limit b+1<2^(9+logFactor n) := by
    rw [Nat.pow_add,show (2:Nat)^9=512 by decide]
    omega
  have hl := (Nat.log2_lt (Nat.succ_ne_zero _)).mpr hp
  have hi := log_pos n
  change (limit b).succ.log2+1≤10*logFactor n
  omega

end DynamicLIS.Square.Dual
