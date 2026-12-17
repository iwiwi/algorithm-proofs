module

public import Sorting.Band
public import Sorting.Block

@[expose] public section

/-!
# Binary search with non-uniform bins and exact payoff accounting

A finite list of desirable outcomes is encoded by a reward per bin.
On any answer path the comparison cost is at most that bin's reward
minus the uniform mean reward. This variant avoids having to track
a separate history for every stream.
-/

namespace Sorting
noncomputable section
open Finset

namespace Cuts
variable {Ω Q : Type} {f : Ω → Q → Bool} {P : Ω → Prop} {x : Ω → ℝ}

/-- Probe the transformed coordinate using the original oracle. -/
theorem power (cx : Cuts f P x) (hx : ∀ ω, P ω → 0 ≤ x ω) (j : ℕ) :
    Cuts f P (fun ω => x ω ^ Tourney.size j) := by
  intro t
  rcases le_or_gt 0 t with ht|ht
  · obtain ⟨q,b,hq⟩ := cx (Tourney.rad j t)
    refine ⟨q,b,fun ω h => ?_⟩
    constructor
    · intro he
      exact (Tourney.pow_rad j ht).symm.le.trans
        (pow_le_pow_left₀ (Tourney.rad_nn j ht) ((hq ω h).1 he) _)
    · intro he
      exact (pow_le_pow_left₀ (hx ω h) ((hq ω h).2 he) _).trans_eq (Tourney.pow_rad j ht)
  · obtain ⟨q,b,hq⟩ := cx (-1)
    refine ⟨q,b,fun ω h => ⟨fun _ => ht.le.trans (pow_nonneg (hx ω h) _),?_⟩⟩
    intro he
    exact (show False by linarith only [(hq ω h).2 he,hx ω h]).elim

/-- A search for a bin always uses exactly k tests. -/
theorem bisect (cx : Cuts f P x) (a k : ℕ) (edge : ℕ → ℝ)
    (h : ∀ ω, P ω → edge a ≤ x ω ∧ x ω ≤ edge (a+2^k)) :
    Game f P (fun ω (i : ℕ) d =>
      a ≤ i ∧ i < a+2^k ∧ edge i ≤ x ω ∧ x ω ≤ edge (i+1) ∧ d = k) := by
  induction k generalizing a P with
  | zero =>
    apply Game.done a
    intro ω hω
    exact ⟨le_rfl,Nat.lt_succ_self _,(h ω hω).1,(h ω hω).2,rfl⟩
  | succ k ih =>
    have he : a + 2^k + 2^k = a + 2^(k+1) := by rw [pow_succ];omega
    apply cx.test (edge (a+2^k))
    · apply Game.mono (ih (cx.restrict fun _ h => h.1) (a+2^k)
        (fun ω hω => ⟨hω.2,he.symm ▸ (h ω hω.1).2⟩)) (fun _ h => h)
      intro ω _ i d h'
      exact ⟨(Nat.le_add_right _ _).trans h'.1,h'.2.1.trans_eq he,h'.2.2.1,h'.2.2.2.1,
        congrArg Nat.succ h'.2.2.2.2⟩
    · apply Game.mono (ih (cx.restrict fun _ h => h.1) a
        (fun ω hω => ⟨(h ω hω.1).1,hω.2⟩)) (fun _ h => h)
      intro ω _ i d h'
      exact ⟨h'.1, h'.2.1.trans_le ((Nat.le_add_right _ _).trans_eq he),
        h'.2.2.1,h'.2.2.2.1,congrArg Nat.succ h'.2.2.2.2⟩

theorem locate (cx : Cuts f P x) (k : ℕ) (edge : ℕ → ℝ)
    (h : ∀ ω, P ω → edge 0 ≤ x ω ∧ x ω ≤ edge (2^k)) :
    Game f P (fun ω (i : ℕ) d =>
      i < 2^k ∧ edge i ≤ x ω ∧ x ω ≤ edge (i+1) ∧ d = k) := by
  simpa only [zero_add,zero_le,true_and] using
    cx.bisect 0 k edge (by simpa only [zero_add] using h)
end Cuts

def mean (n : ℕ) (F : ℕ → ℝ) := (∑ i ∈ range n, F i)/(n:ℝ)

structure Reward (n : ℕ) (F : ℕ → ℝ) (E : ℝ) : Prop where
  count : 0 < n
  small : E ≤ 1/2
  bounds : ∀ i < n, 0 ≤ F i ∧ F i ≤ E

namespace Reward
variable {n : ℕ} {F : ℕ → ℝ} {E : ℝ}

def edge (n : ℕ) (F : ℕ → ℝ) (i : ℕ) : ℝ :=
  ((i:ℝ) + Real.log 2 * ((∑ j ∈ range i, F j) - i*mean n F)) / n

def mass (n : ℕ) (F : ℕ → ℝ) (i : ℕ) := edge n F (i+1) - edge n F i

@[simp] theorem edge_zero : edge n F 0 = 0 := by simp [edge]
theorem edge_last (hn : 0 < n) : edge n F n = 1 := by
  have h : (n:ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  simp [edge,mean,mul_div_cancel₀ _ h,h]

theorem mass_eq (i : ℕ) : mass n F i =
    (1 + Real.log 2 * (F i - mean n F)) / n := by
  rw [mass,edge,edge,sum_range_succ,Nat.cast_succ]
  ring

variable (h : Reward n F E)
include h

theorem cast_pos : 0 < (n:ℝ) := Nat.cast_pos.mpr h.count
theorem E_nn : 0 ≤ E := (h.bounds _ h.count).1.trans (h.bounds _ h.count).2

theorem prefix_bounds {i : ℕ} (hi : i ≤ n) :
    0 ≤ ∑ j ∈ range i, F j ∧ ∑ j ∈ range i, F j ≤ (i:ℝ)*E := by
  have he (j) (hj : j ∈ range i) := h.bounds j ((mem_range.mp hj).trans_le hi)
  refine ⟨sum_nonneg (fun j hj => (he j hj).1),?_⟩
  simpa only [sum_const,nsmul_eq_mul,card_range] using
    sum_le_sum (s := range i) (fun j hj => (he j hj).2)

theorem mean_bounds : 0 ≤ mean n F ∧ mean n F ≤ E := by
  have hp := h.cast_pos
  obtain ⟨h₁,h₂⟩ := h.prefix_bounds le_rfl
  rw [mean,div_le_iff₀ hp,mul_comm E]
  exact ⟨div_nonneg h₁ hp.le,h₂⟩

theorem deviation {i : ℕ} (hi : i ≤ n) :
    |edge n F i - (i:ℝ)/n| ≤ E*((i:ℝ)/n) := by
  have hp := h.cast_pos
  have he := h.E_nn
  obtain ⟨h₁,h₂⟩ := h.prefix_bounds hi
  obtain ⟨h₃,h₄⟩ := h.mean_bounds
  have hs : |(∑ j ∈ range i, F j) - i*mean n F| ≤ (i:ℝ)*E := by
    rw [abs_le]
    constructor <;> linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg (α := ℝ) i),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) i) h₃]
  rw [edge,← sub_div,add_sub_cancel_left,abs_div,abs_of_pos hp,abs_mul,
    abs_of_pos (Real.log_pos (by norm_num : (1:ℝ)<2)),← mul_div_assoc,
    div_le_div_iff_of_pos_right hp,mul_comm E]
  exact (mul_le_of_le_one_left (abs_nonneg _) Box.ln2_le).trans hs

theorem edge_bounds {i : ℕ} (hi : i ≤ n) : 0 ≤ edge n F i ∧ edge n F i ≤ 1 := by
  have he (j) (hj : j < n) : 0 < mass n F j := by
    rw [mass_eq]
    apply div_pos _ h.cast_pos
    have hg := h.mean_bounds
    have hx := h.bounds j hj
    have hh := mul_le_mul_of_nonneg_left (show -(F j-mean n F) ≤ 1/2 by
      linarith only [hg.2,hx.1,h.small]) (Real.log_pos (by norm_num : (1:ℝ)<2)).le
    linarith only [hh,Box.ln2_le]
  have hm : Monotone (fun k => edge n F (min k n)) := by
    apply monotone_nat_of_le_succ
    intro j
    by_cases hh : j < n
    · rw [min_eq_left hh.le,min_eq_left hh]
      exact (sub_pos.mp (he j hh)).le
    · rw [min_eq_right (by omega),min_eq_right (by omega)]
  have hl := hm (Nat.zero_le i)
  have hu := hm hi
  simpa only [Nat.zero_min,min_self,min_eq_left hi,edge_zero,edge_last h.count] using And.intro hl hu

theorem mass_bounds {i : ℕ} (hi : i < n) :
    1/(2*(n:ℝ)) ≤ mass n F i ∧ mass n F i ≤ 2/(n:ℝ) := by
  have ha := h.bounds i hi
  have hb := h.mean_bounds
  have hd : |Real.log 2*(F i-mean n F)| ≤ 1/2 := by
    rw [abs_mul,abs_of_pos (Real.log_pos (by norm_num : (1:ℝ)<2))]
    apply (mul_le_of_le_one_left (abs_nonneg _) Box.ln2_le).trans
    rw [abs_le]
    constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,h.small]
  rw [mass_eq,← div_div]
  rw [abs_le] at hd
  constructor <;> apply (div_le_div_iff_of_pos_right h.cast_pos).mpr <;> linarith

theorem strict {i : ℕ} (hi : i < n) : edge n F i < edge n F (i+1) :=
  sub_pos.mp ((by have := h.cast_pos; positivity : 0 < 1/(2*(n:ℝ))).trans_le (h.mass_bounds hi).1)

theorem cost {i : ℕ} (hi : i < n) : lg (n*mass n F i) ≤ F i - mean n F := by
  have hp : 0 < (n:ℝ)*mass n F i :=
    mul_pos h.cast_pos (sub_pos.mpr (h.strict hi))
  have hh := Real.log_le_sub_one_of_pos hp
  rw [mass_eq,mul_div_cancel₀ _ h.cast_pos.ne'] at hh
  rw [lg,Real.logb,div_le_iff₀ (Real.log_pos (by norm_num)),mass_eq,
    mul_div_cancel₀ _ h.cast_pos.ne']
  linarith only [hh]

end Reward
end
end Sorting
