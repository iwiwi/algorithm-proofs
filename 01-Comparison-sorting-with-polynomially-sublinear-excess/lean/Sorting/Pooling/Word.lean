module

public import Sorting.Pooling.Return

@[expose] public section

/-!
# Ordinary-item tags and the six nominal transitions
-/

namespace Sorting.Pooling.Fold
open Finset

noncomputable section


open scoped Classical

abbrev Word (j : ℕ) := Fin j → Bool
abbrev Label (h : ℝ) (j : ℕ) := Word j × Tile h
def prob : ℝ := 492/1000

def quotaAt (Z : ℝ) (j : ℕ) {h : ℝ} (a : Label h j) := prob^j*goal Z j a.2
def push {j : ℕ} (b : Bool) (u : Word j) : Word (j+1) :=
  Fin.consEquiv (fun _ : Fin (j+1) => Bool) (b,u)
def tailWord {j : ℕ} (u : Word (j+1)) : Word j := fun i => u i.succ

@[simp] theorem push_first {j : ℕ} (b : Bool) (u : Word j) : push b u 0 = b := by
  exact Fin.cons_zero (α := fun _ : Fin (j+1) => Bool) b u

@[simp] theorem push_succ {j : ℕ} (b : Bool) (u : Word j) (i : Fin j) :
    push b u i.succ = u i := by exact Fin.cons_succ (α := fun _ : Fin (j+1) => Bool) b u i

theorem push_back {j : ℕ} (u : Word (j+1)) : push (u 0) (tailWord u) = u := by
  funext i
  refine Fin.cases ?_ (fun k => ?_) i <;> simp [tailWord]

theorem prob_pos : 0 < prob := by norm_num [prob]
theorem prob_le : prob ≤ 1 := by norm_num [prob]
theorem word_count (j : ℕ) : Fintype.card (Word j) = 2^j := by simp [Word]

variable {Z h : ℝ} {j : ℕ}

namespace Setup
variable (s : Setup Z h)

def next (s : Setup Z h) (j : ℕ) (a : Label h j) (p : Bool × ℝ) : Label h (j+1) :=
  (push p.1 a.1,s.forward j a.2 p.1 p.2)

def route (s : Setup Z h) (n : Noise h) (j : ℕ) (a : Label h j) :=
  scatter (univ ×ˢ n.points) (s.next j a) (fun _ => prob / n.points.card)

theorem route_kernel (n : Noise h) (j : ℕ) : Kernel (s.route n j) := by
  intro a
  apply scatter_cap _ (fun _ _ => div_nonneg prob_pos.le (Nat.cast_nonneg _))
  rw [sum_const,nsmul_eq_mul,card_product,card_univ,Fintype.card_bool,
    Nat.cast_mul,Nat.cast_ofNat,mul_assoc,mul_div_cancel₀ _ n.count.ne']
  norm_num [prob]

include s in
theorem quota_nn (hj : j ≤ 6) (a : Label h j) : 0 ≤ quotaAt Z j a :=
  mul_nonneg (pow_nonneg prob_pos.le _) (s.goal_nn hj _)

theorem route_one (n : Noise h) (hj : j+1 ≤ 6) (v : Label h (j+1))
    (hv : On Z (j+1) v.2) {e : ℝ} (he : e ∈ n.points) :
    let f := (tailWord v.1, s.invert j v.2 (v.1 0) e)
    quotaAt Z (j+1) v / n.points.card ≤ quotaAt Z j f * s.route n j f v := by
  let f := (tailWord v.1,s.invert j v.2 (v.1 0) e)
  have ht : s.next j f (v.1 0,e) = v := by
    rw [next]
    dsimp only [f]
    rw [s.return_ok hv hj (v.1 0) n he,push_back]
  have hu : prob/n.points.card ≤ s.route n j f v :=
    scatter_lower (m := fun _ => prob / n.points.card)
      (fun _ _ => div_nonneg prob_pos.le (Nat.cast_nonneg _))
      (mem_product.mpr ⟨mem_univ _,he⟩) ht
  apply le_trans _ (mul_le_mul_of_nonneg_left hu (s.quota_nn (by omega : j ≤ 6) f))
  rw [quotaAt,quotaAt,pow_succ,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (s.return_weight hv hj _ n he)
    (pow_nonneg prob_pos.le _)) prob_pos.le

theorem route_covers (n : Noise h) (hj : j+1 ≤ 6) :
    quotaAt (h := h) Z (j+1) ≤ move (quotaAt Z j) (s.route n j) := by
  intro v
  have hn := s.quota_nn (by omega : j ≤ 6)
  by_cases hv : On Z (j+1) v.2
  · have he : quotaAt Z (j+1) v =
        ∑ _e ∈ n.points, quotaAt Z (j+1) v/n.points.card := by
      rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ n.count.ne']
    rw [he]
    apply (s.route_kernel n j).lower hn v (fun e => (tailWord v.1,s.invert j v.2 (v.1 0) e)) _
      (fun e he => s.route_one n hj v hv he)
    exact fun _ hx _ hy hh => s.return_inj hv hj _ n hx hy (congrArg Prod.snd hh)
  · rw [quotaAt,goal,ite_eq_right hv,mul_zero]
    exact move_nn (s.route_kernel n j) hn v

end Setup

end
end Sorting.Pooling.Fold
