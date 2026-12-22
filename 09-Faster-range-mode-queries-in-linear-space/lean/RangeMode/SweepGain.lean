module

public import RangeMode.SweepEnergy

@[expose] public section

namespace RangeMode.Sweep
open Probe Packed Thin Digits Deep Fringe Ladder

/-- A row in a phase. Columns outside E are ineligible as samples.
Columns inside E carry only those keys still beating earlier samples. -/
structure Test where
  G : Nat
  d : Nat
  E : Mask
  live : MatrixB
  v : Val

namespace Test

def x (p : Test) (h k : Nat) := p.E h && p.live h k
def e (p : Test) := weight p.G p.E
def T (p : Test) := p.d * p.e
def m (p : Test) := sumMask p.G p.d p.x
def lost (p : Test) := gain p.G p.d p.x p.v
def nice (p : Test) (b : Nat) :=
  p.E b && decide (p.m^2 ≤ 4*p.T*p.lost b)

def afterKey (p : Test) (b h k : Nat) := p.live h k && decide (p.v b k < p.v h k)

theorem max_m (p : Test) : p.m ≤ p.T := by
  rw [m,T,e,weight,sumMask,← total_scale]
  apply total_le; intro h _
  unfold x
  cases p.E h
  · simp [weight,bit,total_const]
  · simpa [bit] using Subset.weight_bound p.d (p.live h)

theorem losses (p : Test) (b : Nat) : p.lost b ≤ p.T := by
  apply Nat.le_trans _ p.max_m
  apply total_le
  intro h _
  apply count_le
  intro k _ hk
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hk).1).1

theorem gain_ok (p : Test) (b : Nat) :
    { p with live := p.afterKey b }.m + p.lost b ≤ p.m := by
  simp only [m,lost,sumMask,gain,weight,← total_add]
  apply total_le
  intro h _
  apply total_le
  intro k _
  unfold Test.x
  dsimp only [afterKey,takes]
  by_cases he : p.v b k < p.v h k
  · simp [he,show ¬ p.v h k ≤ p.v b k by omega,bit]
  · cases p.E h <;> cases p.live h k <;> simp [he,bit] <;> split <;> omega

theorem gain_bound (p : Test) (b : Nat) :
    4*p.T*p.lost b ≤ bit (p.E b)*p.m^2 + 4*p.T^2*bit (p.nice b) := by
  cases h : p.E b with
  | false =>
    have he : p.lost b = 0 := by simp [lost,gain,takes,x,h,weight,bit,total_const]
    simp [he]
  | true =>
    by_cases hh : p.m^2 ≤ 4*p.T*p.lost b
    · have he := Nat.mul_le_mul_left (4*p.T) (p.losses b)
      rw [show 4*p.T*p.T = 4*p.T^2 by grind] at he
      simp [nice,h,hh,bit]; omega
    · simp [nice,h,hh,bit]; omega

theorem count_nice (p : Test) :
    p.e*p.m^2 ≤ 4*p.T^2*weight p.G p.nice := by
  have hh := total_le (n := p.G) (fun b _ => p.gain_bound b)
  rw [total_scale,total_add,total_scale] at hh
  have he : total p.G (fun b => bit (p.E b)*p.m^2) = p.m^2 * p.e := by
    simp only [Nat.mul_comm _ (p.m^2),total_scale,e,weight]
  rw [he] at hh
  have hb : p.m^2 ≤ 2*p.d*total p.G p.lost := gain_sum _ _ _ _
  have hs := Nat.mul_le_mul_left (2*p.e) hb
  rw [show 2*p.e*(2*p.d*total p.G p.lost) = 4*p.T*total p.G p.lost by rw [T]; grind] at hs
  change _ ≤ _ + 4*p.T^2*weight p.G p.nice at hh
  rw [Nat.mul_assoc 2 p.e] at hs
  rw [Nat.mul_comm (p.m^2),Nat.mul_assoc 4 (p.T^2)] at hh
  rw [Nat.mul_assoc 4]
  omega

theorem many {p : Test} {a : Nat} (h : 4*p.T < a*p.m) :
    p.e ≤ a^2 * weight p.G p.nice := by
  have hp : 0 < p.T := Nat.lt_of_lt_of_le (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt h)) p.max_m
  have he : 4*p.T^2 ≤ a^2*p.m^2 := by
    have hh := Nat.pow_le_pow_left (Nat.le_of_lt h) 2
    rw [Nat.mul_pow,Nat.mul_pow] at hh
    omega
  have hl := Nat.mul_le_mul_right p.e he
  have hu := Nat.mul_le_mul_left (a^2) p.count_nice
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*p.T^2 from Nat.mul_pos (by decide) (Nat.pow_pos hp))
  grind
end Test

end RangeMode.Sweep
