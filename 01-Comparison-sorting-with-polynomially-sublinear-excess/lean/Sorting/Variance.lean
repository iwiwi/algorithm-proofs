module

public import Sorting.Collision

@[expose] public section

/-!
# A finite second moment estimate for arithmetic progressions
-/

namespace Sorting.Lines
noncomputable section
open Finset

variable {α : Type}

def hits (H J : ℕ) (s : Finset α) (f : α → ℝ) (i : ℕ) (a : ℤ) :=
  ∑ x ∈ s, hit H J (i*f x) a

def dev (H J : ℕ) (s : Finset α) (f : α → ℝ) (i : ℕ) :=
  ∑ a ∈ phases H, ((H:ℝ)*hits H J s f i a - (s.card:ℝ)*J)^2

structure Cloud (H J : ℕ) (ε : ℝ) (s : Finset α) (f : α → ℝ) : Prop where
  pos : 0 < J
  small : J ≤ H
  tol : In01 ε
  many : (H:ℝ) ≤ ε*J*s.card
  sep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 5 ≤ ε*|f x - f y|
  span : ∀ x ∈ s, ∀ y ∈ s, |f x - f y|+2 ≤ ε*J

variable {H J i : ℕ} {s : Finset α} {f : α → ℝ} {ε : ℝ}

theorem Cloud.hp (h : Cloud H J ε s f) : 0 < H := h.pos.trans_le h.small
theorem Cloud.nonempty (h : Cloud H J ε s f) : 0 < (s.card:ℝ) := by
  have he := h.many
  by_contra! hn
  rw [le_antisymm hn (Nat.cast_nonneg _),mul_zero] at he
  exact not_le_of_gt (Nat.cast_pos.mpr h.hp) he

theorem mass_total (h : Cloud H J ε s f) (i : ℕ) :
    ∑ a ∈ phases H, hits H J s f i a = (s.card:ℝ)*J := by
  unfold hits
  rw [sum_comm]
  simp only [hit_mass h.hp h.small,sum_const,nsmul_eq_mul]

theorem dev_eq (h : Cloud H J ε s f) (i : ℕ) :
    dev H J s f i =
    (H:ℝ)^2*(∑ a ∈ phases H, hits H J s f i a ^ 2) - H*((s.card:ℝ)*J)^2 := by
  unfold dev
  simp only [sub_sq,mul_pow,← mul_assoc (2:ℝ),sum_add_distrib,sum_sub_distrib,
    ← sum_mul,← mul_sum,mass_total h,sum_const,nsmul_eq_mul,phases_card]
  ring

theorem hits_sq (H J : ℕ) (s : Finset α) (f : α → ℝ) :
    (∑ i ∈ speeds H, ∑ a ∈ phases H, hits H J s f i a ^ 2) =
    ∑ x ∈ s, ∑ y ∈ s, overlap H J (f x) (f y) := by
  have he (i : ℕ) (a : ℤ) : hits H J s f i a ^ 2 =
      ∑ x ∈ s, ∑ y ∈ s, hit H J (i*f x) a * hit H J (i*f y) a := by
    unfold hits
    rw [sq,sum_mul]
    simp_rw [mul_sum]
  have hh (i : ℕ) : (∑ a ∈ phases H, hits H J s f i a ^ 2) =
      ∑ x ∈ s, ∑ y ∈ s, ∑ a ∈ phases H, hit H J (i*f x) a * hit H J (i*f y) a := by
    simp_rw [he]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
  simp_rw [hh]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  rfl

theorem overlap_sum (h : Cloud H J ε s f) {x : α} (hx : x ∈ s) :
    ∑ y ∈ s, overlap H J (f x) (f y) ≤ (s.card:ℝ)*((1+4*ε)*J^2) := by
  classical
  have he : ∑ y ∈ s, overlap H J (f x) (f y) ≤
      ∑ y ∈ s, ((1+3*ε)*(J:ℝ)^2 + if x = y then (H:ℝ)*J else 0) := by
    apply sum_le_sum
    intro y hy
    by_cases hh : x = y
    · subst y
      rw [ite_eq_left rfl]
      have hp := h.tol.1
      exact (overlap_diagonal h.hp h.small _).trans (le_add_of_nonneg_left (by positivity))
    · rw [ite_eq_right hh,add_zero]
      exact collision_abs h.hp h.small h.tol (h.sep x hx y hy hh) (h.span x hx y hy)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq_of_mem _ _ _ hx] at he
  linarith only [he,mul_le_mul_of_nonneg_right h.many (Nat.cast_nonneg (α := ℝ) J)]

theorem variance (h : Cloud H J ε s f) :
    ∑ i ∈ speeds H, dev H J s f i ≤ 4*ε*(H:ℝ)^2*((s.card:ℝ)*J)^2 := by
  simp only [dev_eq h,sum_sub_distrib,← mul_sum,hits_sq,sum_const,nsmul_eq_mul,speeds_card]
  have hh := sum_le_size (s := s) (fun _ hx => overlap_sum h hx)
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg (H:ℝ))]

end
end Sorting.Lines
