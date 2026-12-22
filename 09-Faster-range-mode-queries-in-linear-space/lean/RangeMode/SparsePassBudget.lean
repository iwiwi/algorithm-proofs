module

public import RangeMode.SparsePassSurvivors

@[expose] public section

namespace RangeMode.SparsePass
open Probe Packed Thin Digits Deep Fringe Ladder

namespace Band

def Small (s : Band) (S : Mask) := weight s.U S*zeta s.l ≤ 8*s.D

theorem survivor_slots {s : Band} {P : Prefixes} {i z g h : Nat} {S : Mask}
    (hp : s.a.b.Monotone P) (hi : i ≤ s.rounds) (hz : z < 4)
    (hgood : s.a.escape P g h ≤ s.B) (hs : s.Small S) :
    weight s.U ((s.input P g h (s.a.cut P g h z) S).keep i)*2^(i/2) ≤ 114*s.B*s.slots i := by
  apply Nat.le_of_mul_le_mul_right _ (zeta_pos (s.l+i))
  rw [Nat.mul_assoc (114*s.B),s.lanes i hi,Nat.mul_assoc 114,← D]
  cases i with
  | zero =>
    rw [Nat.add_zero,show (2:Nat)^(0/2) = 1 by decide,Nat.mul_one]
    exact Nat.le_trans hs (by omega)
  | succ i =>
    have hh := survivors hp hi hz hgood S
    apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide : 0 < 2)
        (Nat.div_le_div_right (by omega : i+1 ≤ s.l+(i+1))))))
    rw [Nat.mul_assoc,Nat.mul_comm (2^((s.l+(i+1))/2)),zeta_mul,
      ← Nat.add_assoc,Nat.pow_succ,← Nat.mul_assoc]
    omega

theorem loaded {s : Band} {i W : Nat} (hi : i ≤ s.rounds)
    (hw : W*2^(i/2) ≤ 114*s.B*s.slots i) :
    (3*s.n i*s.slots i + W)*2^(i/2) ≤ 192*s.B*s.slots i := by
  have hn := Nat.le_trans (Nat.mul_le_mul_left (s.n i)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_le_self i 2))) (Nat.le_of_eq (s.ns i hi))
  have hb := Nat.mul_le_mul_right (s.slots i) hn
  rw [Nat.mul_assoc 8] at hb
  rw [Nat.add_mul,Nat.mul_right_comm (3*s.n i),Nat.mul_assoc 3,Nat.mul_assoc 3,Nat.mul_assoc 192]
  rw [Nat.mul_assoc 114] at hw
  omega

theorem budget {s : Band} {P : Prefixes} {g h z : Nat} {S : Mask}
    (hp : s.a.b.Monotone P) (hz : z < 4)
    (hgood : s.a.escape P g h ≤ s.B) (hs : s.Small S) :
    s.circuit.Budget (s.input P g h (s.a.cut P g h z) S) s.B := by
  refine ⟨s.bp, Nat.le_trans s.count (Nat.le_of_lt Nat.lt_two_pow_self), ?_, ?_⟩
  · intro i hi
    exact loaded hi (survivor_slots hp hi hz hgood hs)
  · have hv := survivors hp (i := s.r-s.l) (Nat.lt_succ_self _) hz hgood S
    rw [Nat.add_sub_of_le s.cap,← s.eq,D,← Nat.mul_assoc] at hv
    exact Nat.le_of_mul_le_mul_right hv s.tp

theorem initial_cost {s : Band} {S : Mask} (hs : s.Small S) :
    Sift.used (s.n 0) (Sift.initial (s.shape 0) S) ≤ 32*s.B := by
  have hh := Sift.size_bound (Sift.initial_ok (s.shape 0) (s.n 0) S)
  rw [s.span_size (Nat.zero_le _)] at hh
  apply Nat.le_of_mul_le_mul_right _ (s.pos 0)
  apply Nat.le_trans hh
  have he : weight s.U S ≤ 8*s.B*s.slots 0 := by
    apply Nat.le_of_mul_le_mul_right _ (zeta_pos s.l)
    rw [Nat.mul_assoc (8*s.B),show s.slots 0*zeta s.l=s.t from s.lanes 0 (Nat.zero_le _),Nat.mul_assoc]
    exact hs
  have hn : s.n 0 = 8*s.B := by simpa using s.ns 0 (Nat.zero_le _)
  change 3*s.n 0*s.slots 0 + weight s.U S ≤ _
  rw [hn,Nat.mul_assoc 3,Nat.mul_assoc 8,Nat.mul_assoc 32]
  rw [Nat.mul_assoc 8] at he
  omega

end Band

end RangeMode.SparsePass
