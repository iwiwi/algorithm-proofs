module

public import DynamicLIS.Spec

@[expose] public section

/-! Weight bounds for the measured sequence trees. -/
set_option autoImplicit false
namespace DynamicLIS.Rope

structure Ratio (a b : Nat) : Prop where
  pos : 0 < a
  lo : a ≤ 3*b
  hi : b ≤ 3*a

theorem Ratio.flip {a b : Nat} (h : Ratio a b) : Ratio b a := by
  obtain ⟨p,l,r⟩ := h
  exact ⟨by omega,r,l⟩

theorem single_ratios {x y b : Nat} (p : 0<b) (h : Ratio y x)
    (lo : 3*b<y+x) (hi : 3*(y+x)≤13*b) (r : x<2*y) :
    Ratio x b ∧ Ratio y (x+b) := by
  obtain ⟨_,_,_⟩ := h
  constructor <;> constructor <;> omega

theorem double_ratios {l r y b : Nat} (p : 0<b) (h : Ratio y (l+r))
    (lo : 3*b<y+(l+r)) (hi : 3*(y+(l+r))≤13*b) (q : 2*y≤l+r)
    (h' : Ratio l r) :
    Ratio y l ∧ Ratio r b ∧ Ratio (y+l) (r+b) := by
  obtain ⟨_,_,_⟩ := h
  obtain ⟨_,_,_⟩ := h'
  refine ⟨?_,?_,?_⟩ <;> constructor <;> omega

def levels (n : Nat) := (n^3).log2+1

theorem levels_step {m n : Nat} (hp : 0<m) (h : 4*m≤3*n) : levels m < levels n := by
  have h₁ := Nat.pow_le_pow_left h 3
  rw [Nat.mul_pow,Nat.mul_pow] at h₁
  have h₂ : 2*m^3 ≤ n^3 := by simp only [show 4^3=64 by decide,show 3^3=27 by decide] at h₁; omega
  have h₃ := Nat.pow_pos (n := 3) hp
  have h₄ : (2*m^3).log2 ≤ (n^3).log2 := (Nat.le_log2 (by omega)).mpr
    (Nat.le_trans (Nat.log2_self_le (by omega)) h₂)
  rw [Nat.log2_two_mul (by omega)] at h₄
  unfold levels
  omega

theorem levels_le {n M : Nat} (hm : n ≤ M) : levels n ≤ 3*logFactor M := by
  by_cases hp : n=0
  · subst n
    have : 0 < logFactor M := Nat.succ_pos _
    simp only [levels,Nat.zero_pow (by decide : 0<3),Nat.log2_zero]
    omega
  have hh : n < 2^logFactor M := Nat.lt_trans (by omega : n<M+1) Nat.lt_log2_self
  have h : n^3 < 2^(3*logFactor M) := by
    rw [Nat.mul_comm,Nat.pow_mul]
    exact Nat.pow_lt_pow_left hh (by decide)
  exact (Nat.log2_lt (by have := Nat.pow_pos (n := 3) (Nat.pos_of_ne_zero hp); omega)).mpr h

end DynamicLIS.Rope
