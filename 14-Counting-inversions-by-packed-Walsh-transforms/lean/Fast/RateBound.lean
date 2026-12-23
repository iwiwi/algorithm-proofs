module

public import Fast.Program

@[expose] public section
namespace Fast.Tab
open Inv

/-- Exponent of the next power of two above the square root of h. -/
def rootLog (q : Slice) := q.h.log2/2+1
def overhead (a : Inv.Scale) := 2^(min (96*((a.K.log2+1).log2.sqrt+1))
  (262144*((a.K.log2+1).log2.log2+1)^2))

theorem overhead_pos (a : Inv.Scale) : 0 < overhead a := Nat.pow_pos (by decide)

namespace Slice
variable (q : Slice)

theorem root_upper : q.h ≤ 2^(2*rootLog q) := by
  have h := q.h.lt_log2_self
  exact h.le.trans (Nat.pow_le_pow_right (by decide) (by unfold rootLog; omega))

theorem root_lower : 2^rootLog q*2^rootLog q ≤ 4*q.h := by
  have h := Nat.log2_self_le (Nat.ne_of_gt q.hp)
  rw [← pow_add]
  have e : rootLog q+rootLog q ≤ 2+q.h.log2 := by unfold rootLog; omega
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) e).trans
    (by rw [pow_add]; exact Nat.mul_le_mul_left _ h)

end Slice

variable {a : Inv.Scale} {q : Slice}

namespace Balanced
variable (s : Balanced a q)
include s

theorem rootLog_bound : 2*rootLog q ≤ (a.K.log2+1).log2 := by
  have he := height_secondary a
  rw [← s.heightEq] at he
  apply (Nat.le_log2 (by omega : a.K.log2+1 ≠ 0)).mpr
  have h : 2*rootLog q ≤ 2+q.h.log2 := by unfold rootLog; omega
  apply (Nat.pow_le_pow_right (by decide : 2>0) h).trans
  rw [pow_add]
  exact (Nat.mul_le_mul_left 4 (Nat.log2_self_le q.hp.ne')).trans he

theorem rootScale :
    (256*rootLog q).sqrt+1 ≤ 12*((a.K.log2+1).log2.sqrt+1) := by
  have hh := s.rootLog_bound
  have k := Nat.sqrt_le (256*rootLog q)
  have l := Nat.lt_succ_sqrt (a.K.log2+1).log2
  by_contra! h
  nlinarith

theorem rate : Cascade.best (rootLog q) ≤ 2^rootLog q*overhead a := by
  have h1 := s.rootScale
  have h2 := Cascade.log_mono (show rootLog q ≤ (a.K.log2+1).log2 by
    have := s.rootLog_bound; omega)
  unfold Cascade.best overhead
  rw [← pow_add]
  rcases le_total (96*((a.K.log2+1).log2.sqrt+1))
      (262144*((a.K.log2+1).log2.log2+1)^2) with h|h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))
  rw [min_eq_right h]
  exact (min_le_right _ _).trans (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ h2) 2)) _))

theorem gates : q.field.gates ≤ q.s*(2^rootLog q*overhead a) :=
  (q.field.gate_cost q.root_upper).2.trans (Nat.mul_le_mul_left _ s.rate)

theorem ratio : a.K ≤ 32*(q.B*q.B)*2^rootLog q := by
  have he : a.K*a.K ≤ (32*(q.B*q.B)*2^rootLog q)^2 := by
    apply s.upper.trans
    have h := q.root_upper
    rw [two_mul,pow_add] at h
    have hz := Nat.mul_le_mul_right (q.B^4) h
    nlinarith [Nat.zero_le (q.h*q.B^4)]
  rw [sq] at he
  exact Nat.le_of_not_gt (fun h => Nat.not_le_of_gt (Nat.mul_lt_mul_of_lt_of_lt h h) he)

theorem roundsBound : rounds a q.field ≤ 262144*q.B := by
  apply chunks_le s.fits.upper_pos q.Lp
  rw [mul_assoc,← q.Wrow]
  exact (Nat.sub_le _ _).trans s.fills

theorem levelsBound : rounds a q.field*(q.L/q.h)*q.h ≤ 2*a.K := by
  rw [Nat.mul_assoc,Nat.div_mul_cancel q.dividesL]
  have k := Nat.mul_div_le (a.K-3*q.h-1) q.L
  rw [Nat.mul_comm] at k
  change ((a.K-3*q.h-1)/q.L+1)*q.L ≤ _
  rw [Nat.succ_mul]
  have hl : q.L ≤ a.K := q.L_le_W.trans s.fits.Wle
  omega

theorem stageBound :
    (stageTime a q.field+60)*q.B ≤ 4096*a.N*(2^rootLog q*overhead a) := by
  let x := 2^rootLog q*overhead a
  have hx : 0 < x := Nat.mul_pos (Nat.pow_pos (by decide)) (overhead_pos _)
  have h1 : 3000*q.s+800*q.field.gates ≤ 4000*q.s*x := by
    have g : q.field.gates ≤ q.s*x := s.gates
    have := Nat.le_mul_of_pos_right q.s hx
    rw [mul_assoc]
    omega
  have h2 : stageTime a q.field*q.B ≤ 4000*a.N*x := by
    apply (Nat.mul_le_mul_right q.B (Nat.mul_le_mul_left (a.N/q.M) h1)).trans
    calc
      _ = 4000*(q.M*(a.N/q.M))*x := by unfold Slice.M; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_div_le _ _))
  have h3 : q.B ≤ a.N*x := (q.Bm.trans ((q.elt_lt (le_refl _)).le.trans s.fits.up)).trans
    (Nat.le_mul_of_pos_right _ hx)
  change _ ≤ 4096*a.N*x
  rw [Nat.add_mul,Nat.mul_assoc 4096]
  rw [Nat.mul_assoc 4000] at h2
  omega

theorem allLevels :
    rounds a q.field*(q.L/q.h)*(stageTime a q.field+60) ≤ 1048576*a.N*q.B*overhead a := by
  let x := 2^rootLog q
  have h1 := Nat.mul_le_mul s.levelsBound s.stageBound
  have h2 := Nat.mul_le_mul_right (4096*a.N*(x*overhead a)) (Nat.mul_le_mul_left 2 s.ratio)
  have h3 := Nat.mul_le_mul_left (262144*a.N*(q.B*q.B)*overhead a) q.root_lower
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos q.hp q.Bp)
  calc
    _ = rounds a q.field*(q.L/q.h)*q.h*((stageTime a q.field+60)*q.B) := by ring
    _ ≤ _ := h1.trans h2
    _ = 262144*a.N*(q.B*q.B)*overhead a*(2^rootLog q*2^rootLog q) := by unfold x; ring
    _ ≤ _ := h3
    _ = _ := by ring

end Balanced
end Fast.Tab
