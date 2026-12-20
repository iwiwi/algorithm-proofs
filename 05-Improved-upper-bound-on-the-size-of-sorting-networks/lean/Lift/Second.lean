module

public import Lift.Tilt

/-! # Simultaneous penalties for the two kinds of holes -/
@[expose] public section
namespace VariableTree
open DarbouxLog SubQuadraticSort SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb

namespace Profiles

namespace Sampling


variable {n k j Z : Nat} {v w R t f : Rat}

theorem matrix_low (f t v w : Rat) :
    let V := matrix (marking f 0 t 1) (toll v w)
    V false false = pure f t w ∧ meanMixed V = linear f (t*v) ∧ V true true = 1 := by
  simp [matrix,entry,marking,toll,mixedMarked,pureMarked,meanMixed,linear,pure,Rat.div_def]
  have : (2:Rat)⁻¹*2 = 1 := by decide +kernel
  grind

theorem matrix_high (f t v w : Rat) :
    let V := matrix (marking 0 f 1 t) (toll v w)
    V true true = pure f t w ∧ meanMixed V = linear f (t*v) ∧ V false false = 1 := by
  simp [matrix,entry,marking,toll,mixedMarked,pureMarked,meanMixed,linear,pure,Rat.div_def]
  have : (2:Rat)⁻¹*2 = 1 := by decide +kernel
  grind

theorem total_low (f t v w : Rat) :
    total (matrix (marking f 0 t 1) (toll v w)) n k j =
    pure f t w ^ (n+j-k) * linear f (t*v) ^ (k-2*j) := by
  obtain ⟨h₁,h₂,h₃⟩ := matrix_low f t v w
  rw [total,h₁,h₂,h₃,one_power,Rat.mul_one]

theorem total_high (f t v w : Rat) :
    total (matrix (marking 0 f 1 t) (toll v w)) n k j =
    pure f t w ^ j * linear f (t*v) ^ (k-2*j) := by
  obtain ⟨h₁,h₂,h₃⟩ := matrix_high f t v w
  rw [total,h₁,h₂,h₃,one_power,Rat.one_mul,Rat.mul_comm]

theorem ratio_zero (n : Nat) : Ratio 0 n 0 :=
  ⟨Nat.zero_le _,Rat.le_refl,by decide,by rw [Rat.mul_zero]; rfl⟩

/-- One expression for either side, differing only in the size K
of the population that contains the Z holes and the count l of
pure pairs in that population. -/
def charge (n k j K Z l : Nat) (v w R : Rat) :=
  ordinary n k j * dual K (k-2*j) Z l v w R

structure Fees (v w R : Rat) : Prop where
  positive : 0 < v
  top : v ≤ 1
  nn : 0 ≤ w
  cap : w ≤ 1
  bottom : 1 ≤ R

theorem charge_nn (n k j K Z l : Nat) (he : k-2*j ≤ K) (h : Fees v w R) :
    0 ≤ charge n k j K Z l v w R :=
  rat_mul_nonneg (ordinary_nn _ _ _)
    (dual_nn _ _ _ _ he h.positive h.nn h.cap h.bottom)

theorem remove_tilt {s K l : Nat} {x y : Rat} (h : Fees v w R)
    (hs : 2*l+s=K) (hz : Z ≤ K) (hy : 0 ≤ y)
    (ht : t=tilt (fraction s K) v R)
    (hx : t^Z * x ≤ y * (pure (fraction Z K) t w ^ l *
      linear (fraction Z K) (t*v) ^ s)) :
    x ≤ y * dual K s Z l v w R := by
  subst t
  have hb := tilt_bound hs hz h.positive h.top h.nn h.cap h.bottom
  have hp := ratio (k:=s) (n:=K) (by omega)
  have hu := tilt_ge hp.nn hp.le h.positive h.top h.bottom
  apply Rat.le_of_mul_le_mul_left _
    (rat_pow_pos (by grind : 0 < tilt (fraction s K) v R) Z)
  apply Rat.le_trans (Rat.le_trans hx (Rat.mul_le_mul_of_nonneg_left hb hy))
  grind

theorem second_low (x y : Word (2*n)) (ho : Under x y)
    (hl : Legal n (weight x) j) (h : Fees v w R) :
    fixed (lows x y) (toll v w) j ≤
    charge n (weight x) j (2*n-weight x) (weight y-weight x) (n+j-weight x) v w R := by
  obtain ⟨hx,hy⟩ := low_color x y ho
  let K := 2*n-weight x
  let s := weight x-2*j
  let t := tilt (fraction s K) v R
  have h₀ : weight (bits (lows x y))=weight x := rfl
  have h₁ := ratio (zero_count (lows x y))
  have h₂ : Ratio (occ (lows x y) (true,true)) (weight (bits (lows x y))) 0 := by
    rw [hy]; exact ratio_zero _
  have ht : 1 ≤ t := tilt_ge (ratio hl.z).nn (ratio hl.z).le h.positive h.top h.bottom
  have hm := tilted (lows x y) (toll_nn (Rat.le_of_lt h.positive) h.nn) h₁ h₂
    (by grind : 0 ≤ t) (by decide : (0:Rat) ≤ 1) j
  rw [h₀,hx,one_power,Rat.mul_one,total_low,← Rat.mul_assoc (loss _ _)] at hm
  have hz := zero_count (lows x y)
  rw [hx,h₀] at hz
  exact remove_tilt h hl.plain hz (ordinary_nn _ _ _) rfl hm

theorem second_high (x y : Word (2*n)) (ho : Under x y)
    (hl : Legal n (weight y) j) (h : Fees v w R) :
    fixed (highs x y) (toll v w) j ≤
    charge n (weight y) j (weight y) (weight y-weight x) j v w R := by
  obtain ⟨hx,hy⟩ := high_color x y ho
  let K := weight y
  let s := weight y-2*j
  let t := tilt (fraction s K) v R
  have h₀ : weight (bits (highs x y))=weight y := rfl
  have h₁ : Ratio (occ (highs x y) (false,true)) (2*n-weight (bits (highs x y))) 0 := by
    rw [hx]; exact ratio_zero _
  have h₂ := ratio (one_count (highs x y))
  have hp := ratio (Nat.sub_le (weight y) (2*j))
  have ht : 1 ≤ t := tilt_ge hp.nn hp.le h.positive h.top h.bottom
  have hm := tilted (highs x y) (toll_nn (Rat.le_of_lt h.positive) h.nn) h₁ h₂
    (by decide : (0:Rat) ≤ 1) (by grind : 0 ≤ t) j
  rw [h₀,hy,one_power,Rat.one_mul,total_high,← Rat.mul_assoc (loss _ _)] at hm
  have hz := one_count (highs x y)
  rw [hy,h₀] at hz
  exact remove_tilt h hl.full hz (ordinary_nn _ _ _) rfl hm

end Sampling
end Profiles
end VariableTree
