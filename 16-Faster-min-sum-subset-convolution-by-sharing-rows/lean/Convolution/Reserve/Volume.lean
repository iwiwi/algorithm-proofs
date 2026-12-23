module

public import Convolution.Reserve.Regions

@[expose] public section
set_option autoImplicit false
set_option exponentiation.threshold 3500

namespace MSSC.Reserve

def volume (t : SplitPlan) := ways t.A t.B t.C * ways t.x t.y t.z
def quota (n : Nat) := 3^3500*(n+1)^4

theorem positive (t : SplitPlan) : 0 < volume t :=
  Nat.mul_pos (ways_pos ..) (ways_pos ..)

namespace Pattern

variable (p : Pattern)

theorem packed (r : Nat) :
    let w := p.data
    (w.growth*2000000)^(w.N*r)*w.capDen^r ≤ (2706927*1000000)^(w.N*r)*w.capNum^r := by
  intro w
  have a := Nat.mul_le_mul_right (1000000^w.N) (Nat.le_of_lt p.volume_check)
  change (2*w.growth)^w.N*w.capDen*1000000^w.N ≤ 2706927^w.N*w.capNum*1000000^w.N at a
  rw [Nat.mul_right_comm,Nat.mul_right_comm _ w.capNum,← Nat.mul_pow,← Nat.mul_pow,
    Nat.mul_comm 2 w.growth,Nat.mul_assoc] at a
  rw [Nat.pow_mul,Nat.pow_mul,← Nat.mul_pow,← Nat.mul_pow]
  exact Nat.pow_le_pow_left a _

theorem full (n : Nat) :
    let w := p.data
    (w.growth*2000000)^n*w.capDen^(p.reps n) ≤
      3^3500*(2706927*1000000)^n*w.capNum^(p.reps n) := by
  intro w
  let r := p.reps n
  obtain ⟨t,ht⟩ : ∃ t, n = w.N*r+t := Nat.exists_eq_add_of_le (p.used n)
  have hg : (w.growth*2000000)^t ≤ 3^3500*(2706927*1000000)^t := by
    have hr : n ≤ w.N*r+3500 := p.rounded n
    have h : w.growth*2000000 ≤ 3*(2706927*1000000) :=
      Nat.le_trans (Nat.mul_le_mul_right _ p.pos.2.2.2.2.2.2) (by decide)
    apply Nat.le_trans (Nat.pow_le_pow_left h t)
    rw [Nat.mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  change (w.growth*2000000)^n*w.capDen^r ≤ 3^3500*(2706927*1000000)^n*w.capNum^r
  have e : ∀ m, m=w.N*r+t → (w.growth*2000000)^m*w.capDen^r ≤
      3^3500*(2706927*1000000)^m*w.capNum^r := by
    rintro _ rfl
    rw [Nat.pow_add,Nat.pow_add,Nat.mul_right_comm]
    apply Nat.le_trans (Nat.mul_le_mul (p.packed r) hg)
    generalize 3^3500=c
    exact Nat.le_of_eq (by ac_rfl)
  exact e n ht

theorem estimate (n : Nat) :
    let w := p.data
    let r := p.reps n
    w.capNum^r ≤ (n+1)^4 * (volume (p.plan r) * w.capDen^r) := by
  intro w r
  have h₁ : w.m*r ≤ n := Nat.le_trans (Nat.mul_le_mul_right r (Nat.le_add_right w.m w.d))
    (p.dims_le n)
  have h₂ : w.d*r ≤ n := Nat.le_trans (Nat.mul_le_mul_right r (Nat.le_add_left w.d w.m))
    (p.dims_le n)
  have h : w.preNum^r ≤ (n+1)^2 * (ways (w.a*r) (w.b*r) (w.a*r) * w.preDen^r) :=
    Nat.le_trans (tri_floor w.a w.b w.a r p.pos.2.1 p.pos.1)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.succ_le_succ h₁) _))
  have g : w.postNum^r ≤ (n+1)^2 * (ways (w.x*r) (w.x*r) (w.z*r) * w.postDen^r) :=
    Nat.le_trans (tri_floor w.x w.x w.z r p.pos.2.2.1 p.pos.2.2.2.1)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.succ_le_succ h₂) _))
  rw [Data.capNum,Data.capDen,Nat.mul_pow,Nat.mul_pow]
  apply Nat.le_trans (Nat.mul_le_mul h g)
  rw [show (n+1)^4=(n+1)^2*(n+1)^2 by rw [← Nat.pow_add]]
  change _ ≤ _ * (ways (w.a*r) (w.b*r) (w.a*r) * ways (w.x*r) (w.x*r) (w.z*r) * _)
  exact Nat.le_of_eq (by ac_rfl)

theorem allowance {n W : Nat} (hw : W * 1000000^n ≤ p.data.growth^n) :
    W ≤ quota n * passes n * volume (p.dims n) := by
  let r := p.reps n
  let w := p.data
  have h := p.full n
  have e : W*(1000000^n*2000000^n) ≤ (w.growth*2000000)^n := by
    rw [← Nat.mul_assoc,Nat.mul_pow]
    exact Nat.mul_le_mul_right _ hw
  have g : 3^3500*(2706927*1000000)^n ≤ 3^3500*((2000000^n*passes n)*1000000^n) := by
    rw [Nat.mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (pass_lower n))
  have hp : 0 < w.capDen^r := Nat.pow_pos (Nat.mul_pos p.pre_pos p.post_pos)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 1000000^n*2000000^n from
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
  apply Nat.le_of_mul_le_mul_right _ hp
  apply Nat.le_trans (Nat.mul_le_mul_right _ e)
  apply Nat.le_trans h
  apply Nat.le_trans (Nat.mul_le_mul g (p.estimate n))
  unfold quota w r dims
  generalize 3^3500=c
  exact Nat.le_of_eq (by ac_rfl)

end Pattern
end MSSC.Reserve
