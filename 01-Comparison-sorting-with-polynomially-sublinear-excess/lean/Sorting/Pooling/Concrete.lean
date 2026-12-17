module

public import Sorting.Pooling.Capacity

@[expose] public section

/-!
# The explicit parameters for a shared pivot with all inequalities checked
-/

namespace Sorting.Pooling
open Finset

noncomputable section


open Fold Gear
open Tourney (size)
set_option exponentiation.threshold 10000
namespace Growth
variable {B M x : ℝ} {m : ℕ} (t : Growth B M x m)
include t

theorem rho_le : B/10^24 ≤ 1/x^995 := by
  rw [le_div_iff₀ (pow_pos t.xp _)]
  linarith only [t.small (by decide : 995 < 1000)]

theorem capacity : 10^30 ≤ x^16 := (le_trans (by norm_num) (t.many (by decide)))

theorem physical : 1000*(x^16)^6 ≤ (size (m*990):ℝ) := by
  rw [t.dyad,←pow_mul]
  change 1000*x^96 ≤ x^990
  linarith only [t.gap (by decide : 96 < 990),pow_pos t.xp 96]

theorem target_slot : 8/x^16 ≤ B/10^27*size (m*990) := by
  rw [t.dyad,show 8/x^16 = 8*(1/x^16) by ring]
  linarith only [t.down (by decide : 1005 < 16+990),mul_pos t.bp (pow_pos t.xp 990)]

theorem coarse_fast : B*x^112*(x^16)^12 ≤ 1 := by
  rw [←pow_mul,mul_assoc,←pow_add]
  exact (t.small (by decide)).trans (by norm_num)

def rig {n : Noise (1/x^1030)} (hn : FullNoise (size (m*990)) (size (m*25)) n) :
    Rig B (1/x^1030) where
  γ := 1/x^995
  ρ := B/10^24
  κ := 1/x^1010
  R := size (m*990)
  K := size (m*25)
  H := size (m*192)
  J := size (m*176)
  r := m*990
  k := m*25
  m := size (m*450)
  n := n
  G := x^16
  b := B*x^112
  A := 1/x^500
  X := B*x^110
  bp := t.bp
  tiny := t.tiny
  mp := Nat.cast_pos.mp (t.dyad_p _)
  kp := one_div_pos.mpr (pow_pos t.xp _)
  kt := by linarith only [t.inv (by decide : 1005 < 1010),t.bp]
  gt := (t.inv_small (by decide)).trans (by norm_num)
  rg := t.rho_le
  rt := by linarith only [t.bp]
  noise := hn
  radix := rfl
  bins := rfl
  scale := t.slot_scale
  big := t.capacity
  many := t.physical
  wide := by
    rw [t.dyad]
    exact one_div_le_one_div_of_le (pow_pos t.xp _) (pow_le_pow_right₀ t.one (by decide))
  εp := mul_pos t.bp (pow_pos t.xp _)
  fast := t.coarse_fast
  gap := by rw [t.dyad];exact t.span_small
  hit := t.target_slot
  tilt := by rw [t.dyad,t.dyad];exact t.tilt_small
  pay := by rw [t.dyad];exact t.pay_small
  small := by linarith only [t.inv_small (by decide : 0 < 500)]
  move := by rw [t.dyad,t.dyad];exact t.move_small
  space := by rw [t.dyad,t.dyad];exact t.space_bound
  load := by rw [t.dyad,t.dyad];exact t.load_bound
  xp := mul_pos t.bp (pow_pos t.xp _)
  short := t.short_bound
  long := by rw [t.dyad];exact t.long_bound

end Growth

end
end Sorting.Pooling
