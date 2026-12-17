module

public import Sorting.Price
public import Sorting.Slots

@[expose] public section

/-!
# Pricing a fine binary search with a prescribed linear term
-/

namespace Sorting.Jitter
noncomputable section
open Finset

def node (s : Span) (K i : ℕ) := s.lo + (((i:ℝ)+1/2)/K)*s.len
def edge (s : Span) (K : ℕ) (F : ℕ → ℝ) (i : ℕ) := s.lo + Reward.edge K F i * s.len

variable {s : Span} {K i : ℕ} {A P S E : ℝ} {F D : ℕ → ℝ}

theorem node_has (s : Span) (hi : i < K) : s.Has (node s K i) := by
  have hp : 0 < (K:ℝ) := Nat.cast_pos.mpr (Nat.zero_le _ |>.trans_lt hi)
  have ht : (i:ℝ)+1 ≤ K := by exact_mod_cast hi
  have he : ((i:ℝ)+1/2)/K ≤ 1 := (div_le_one hp).mpr (by linarith)
  have hh := mul_le_of_le_one_left s.pos.le he
  exact ⟨le_add_of_nonneg_right (mul_nonneg (by positivity) s.pos.le),
    (add_le_add_right hh s.lo).trans_eq s.end_eq⟩

theorem node_shift (s : Span) (hi : i < K) :
    |node s K i - s.mid| ≤ s.len := by
  obtain ⟨hl,hu⟩ := node_has s hi
  rw [abs_le,Span.mid,Span.len]
  constructor <;> linarith only [hl,hu]

theorem mean_nodes (s : Span) (hk : 0 < K) : mean K (node s K) = s.mid := by
  have hp : 0 < (K:ℝ) := Nat.cast_pos.mpr hk
  have hr : (∑ i ∈ range K, (i:ℝ))*2 = K*((K:ℝ)-1) := by
    have he := congrArg (fun i : ℕ => (i:ℝ)) (sum_range_id_mul_two K)
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum,Nat.cast_sub hk,Nat.cast_one] using he
  simp only [mean,node,sum_add_distrib,sum_const,nsmul_eq_mul,card_range,
    ← sum_mul,← sum_div,Span.mid,Span.len]
  field_simp
  linarith only [congrArg (fun a : ℝ => a*(s.hi-s.lo)) hr]

def tilt (s : Span) (K : ℕ) (A P S : ℝ) (D : ℕ → ℝ) (i : ℕ) :=
  (Real.log 2)⁻¹ * (A - S*(node s K i - s.mid) + P*D i)

structure Tiltable (s : Span) (K : ℕ) (A P S : ℝ) (D : ℕ → ℝ) : Prop where
  count : 0 < K
  price : 0 ≤ P
  cap : P ≤ A
  bias : |S| *s.len ≤ A
  small : 6*A ≤ 1/2
  target : ∀ i < K, In01 (D i)

theorem Tiltable.reward (h : Tiltable s K A P S D) :
    Reward K (tilt s K A P S D) (6*A) := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨h.count,h.small,?_⟩
  intro i hi
  have he : |S*(node s K i - s.mid)| ≤ A := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (node_shift s hi) (abs_nonneg S)).trans h.bias
  have hl := mul_nonneg h.price (h.target i hi).1
  have hu := (mul_le_of_le_one_right h.price (h.target i hi).2).trans h.cap
  rw [abs_le] at he
  rw [tilt,inv_mul_le_iff₀ hp]
  refine ⟨mul_nonneg (inv_pos.mpr hp).le (by linarith only [he.2,hl]),?_⟩
  linarith only [he.1,hu,mul_le_mul_of_nonneg_right ln2_half (h.price.trans h.cap)]

theorem Tiltable.cancel (h : Tiltable s K A P S D) (i : ℕ) :
    (tilt s K A P S D i - mean K (tilt s K A P S D)) * Real.log 2 =
      -S*(node s K i - s.mid) + P*(D i - mean K D) := by
  unfold tilt
  rw [mean.mul,mean.add,mean.sub,mean.const h.count,mean.mul,mean.sub,mean.const h.count,
    mean_nodes s h.count,mean.mul,← mul_sub,mul_right_comm,inv_mul_cancel₀
      (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
  ring

theorem edge_bounds (s : Span) (h : Reward K F E) (hi : i ≤ K) :
    s.Has (edge s K F i) := by
  obtain ⟨hl,hu⟩ := h.edge_bounds hi
  exact ⟨le_add_of_nonneg_right (mul_nonneg hl s.pos.le),
    (add_le_add_right (mul_le_of_le_one_left s.pos.le hu) s.lo).trans_eq s.end_eq⟩

theorem edge_width (s : Span) (h : Reward K F E) (hi : i < K) :
    edge s K F i < edge s K F (i+1) :=
  add_lt_add_right (mul_lt_mul_of_pos_right (h.strict hi) s.pos) _

theorem edge_control (s : Span) (h : Reward K F E) (hi : i < K) :
    node s K i - (E+1/K)*s.len ≤ edge s K F i ∧
    edge s K F (i+1) ≤ node s K i + (E+1/K)*s.len := by
  have hh {j : ℕ} (hj : j ≤ K) := abs_sub_le_iff.mp
    ((h.deviation hj).trans (mul_le_of_le_one_right h.E_nn (Tourney.step_mem h.count hj).2))
  have hl := (hh hi.le).2
  have hu := (hh hi).1
  rw [Nat.cast_succ,add_div] at hu
  have hp := div_nonneg (by norm_num : (0:ℝ) ≤ 1) (Nat.cast_nonneg (α := ℝ) K)
  unfold node edge
  rw [add_div ((i:ℝ)) (1/2),div_right_comm (1:ℝ) 2 (K:ℝ)]
  constructor <;> linarith only [mul_le_mul_of_nonneg_right hl s.pos.le,
    mul_le_mul_of_nonneg_right hu s.pos.le,mul_nonneg hp s.pos.le]

end
end Sorting.Jitter
