module

public import Diameter.Phase.Problem
public import Diameter.Bands.Period

@[expose] public section

/-!
# Two integer metrics from triangle slacks
-/

namespace Diameter.Phase

def coarse (P b x : Int) := P*((x+b)/P)
def fine (P b x : Int) := x-(P-(3*b+1))*((x+b)/P)

variable {P b x k e : Int}

theorem read (a : 0 ≤ b) (h : 3*b < P)
    (v : x = P*k+e) (l : -b ≤ e) (u : e ≤ b) :
    coarse P b x = P*k ∧ fine P b x = (3*b+1)*k+e := by
  rw [coarse,fine,v,(Bands.quotient a h l u k).1,Int.sub_mul]
  omega

theorem contract (a : 0 ≤ b) (h : 3*b < P) (t : 0 ≤ x)
    (v : x = P*k+e) (l : -b ≤ e) (u : e ≤ b) :
    (0 ≤ P*k ∧ P*k ≤ x+b) ∧ (0 ≤ (3*b+1)*k+e ∧ (3*b+1)*k+e ≤ x) := by
  have s : 0 ≤ k := by
    apply Int.le_of_not_gt
    intro w
    have j := Int.mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) (show 0 ≤ P by omega)
    rw [Int.mul_neg_one] at j
    omega
  have w := Int.mul_nonneg (show 0 ≤ P by omega) s
  have j := Int.mul_le_mul_of_nonneg_right (show 3*b+1 ≤ P by omega) s
  have d := Bands.sign a (show 3*b < 3*b+1 by omega) (show 3*b+1 ≤ P by omega)
    (e:=-e) (by omega) (by omega) (-k)
  rw [Int.mul_neg,Int.mul_neg] at d
  omega

theorem tri (a : 0 ≤ b) (h : 3*b < P)
    {k₁ k₂ k₃ e₁ e₂ e₃ : Int} (l₁ : -b ≤ e₁) (u₁ : e₁ ≤ b)
    (l₂ : -b ≤ e₂) (u₂ : e₂ ≤ b) (l₃ : -b ≤ e₃) (u₃ : e₃ ≤ b)
    (o : P*k₁+e₁ ≤ P*k₂+e₂+(P*k₃+e₃)) :
    P*k₁ ≤ P*k₂ + P*k₃ ∧
    (3*b+1)*k₁+e₁ ≤ (3*b+1)*k₂+e₂+((3*b+1)*k₃+e₃) ∧
    (P*k₁+e₁ = P*k₂+e₂+(P*k₃+e₃) →
      P*k₁ = P*k₂+P*k₃ ∧
      (3*b+1)*k₁+e₁ = (3*b+1)*k₂+e₂+((3*b+1)*k₃+e₃)) := by
  let q := k₁-k₂-k₃
  have s := Bands.sign a (show 3*b < 3*b+1 by omega) (show 3*b+1 ≤ P by omega)
    (e:=e₁-e₂-e₃) (by omega) (by omega) q
  have bounds : P*q ≤ 0 ∧ (P*q+(e₁-e₂-e₃) = 0 → P*q = 0) := by
    have e : P*q = P*k₁-P*k₂-P*k₃ := by simp [q,Int.mul_sub]
    rcases Int.lt_trichotomy q 0 with t|t|t
    · have j := Int.mul_le_mul_of_nonneg_left (show q ≤ -1 by omega) (show 0 ≤ P by omega)
      rw [Int.mul_neg_one] at j
      omega
    · simp [t]
    have j := Int.mul_le_mul_of_nonneg_left (show 1 ≤ q by omega) (show 0 ≤ P by omega)
    rw [Int.mul_one] at j
    omega
  simp only [q,Int.mul_sub] at s bounds
  omega

end Diameter.Phase
