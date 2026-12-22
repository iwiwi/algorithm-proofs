module

public import RangeMode.PackedGate

@[expose] public section

namespace RangeMode.Packed.Plan
open Probe Patch

def failures (z : Plan) (P : Prefixes) (i j : Nat) :=
  total z.s fun u => total z.D fun k => bit (z.noise P (z.sample P u) k i j)

def flagged (z : Plan) (P : Prefixes) (i j : Nat) :=
  z.uncovered (z.want P) z.s i j || decide (z.B < z.failures P i j)

theorem error_vol (z : Plan) (P : Prefixes) :
    square z.Q (z.failures P) ≤ z.s*(z.D*(z.Q*(4*z.e*z.W))) := by
  unfold failures
  rw [square_flip]
  apply total_bound
  intro u _
  rw [square_flip]
  apply total_bound
  intro k _
  unfold square
  rw [total_flip]
  exact total_bound (fun _ _ => error_bound _ _ _ _ _)

theorem error_limit (z : Plan) :
    z.s*(z.D*(z.Q*(4*z.e*z.W))) ≤ z.B*(16*z.core) := by
  have hh : z.R*z.e*z.W = z.Q := by rw [z.grid,z.buckets,R]
  have hp : z.W^2*z.t^2 ≤ z.R := by
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left z.tw 2))
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right z.wp (by decide)
  have hz : 0 < z.R := Nat.pow_pos z.wp
  apply Nat.le_of_mul_le_mul_right _ hz
  calc
    _ = 16*z.W*z.D*(z.Q*(z.R*z.e*z.W)) := by rw [s]; grind
    _ = 16*z.W*z.D*(z.core*(z.t*z.W)) := by rw [hh,← Nat.pow_two,z.grid_core]
    _ = z.B*(16*z.core)*(z.W^2*z.t^2) := by rw [z.d_eq]; grind
    _ ≤ _ := Nat.mul_le_mul_left _ hp

theorem flagged_bound {z : Plan} {P : Prefixes} (h : z.Counts P) :
    square z.Q (fun i j => bit (z.flagged P i j)) ≤ 17*z.core := by
  have he : square z.Q (fun i j => bit (decide (z.B < z.failures P i j))) ≤ 16*z.core := by
    apply Nat.le_of_mul_le_mul_left _ z.bp
    rw [← square_scale]
    apply Nat.le_trans _ (Nat.le_trans (z.error_vol P) z.error_limit)
    apply square_le
    intro i _ j _
    by_cases ha : z.B < z.failures P i j
    · simpa [ha,bit] using Nat.le_of_lt ha
    · simp [ha,bit]
  have hm := few_missing (enough h)
  rw [lost] at hm
  apply Nat.le_trans _ (Nat.le_trans (Nat.add_le_add hm he) (by omega))
  rw [← square_add]
  apply square_le
  intro i _ j _
  unfold flagged
  cases z.uncovered (z.want P) z.s i j <;> cases decide (z.B < z.failures P i j) <;> decide

def chosen (z : Plan) (P : Prefixes) (i j : Nat) :=
  z.sample P (z.best P i j)

def output (z : Plan) (P : Prefixes) (i j k : Nat) :=
  z.keep P (z.chosen P i j) k i j

theorem candidates {z : Plan} {P : Prefixes} {i j : Nat} (h : z.Counts P)
    (hf : z.flagged P i j = false) :
    total z.D (fun k => bit (z.output P i j k)) ≤ 6*z.B ∧
    (i ≤ j → ∀ k < z.D, score P i j (z.chosen P i j) < score P i j k →
      z.output P i j k = true) := by
  have hf' : z.uncovered (z.want P) z.s i j = false ∧ z.failures P i j ≤ z.B := by
    simpa [flagged] using hf
  obtain ⟨hp,hr⟩ := best_ok h hf'.1
  refine ⟨?_,fun hi _ hk hw => keep_wins h (z.sample_lt _ _) hk hp hi hw⟩
  have he : total z.D (fun k => bit (z.noise P (z.chosen P i j) k i j)) ≤ z.B :=
    Nat.le_trans (one_term (z.best_lt P i j)
      (fun u => total z.D fun k => bit (z.noise P (z.sample P u) k i j))) hf'.2
  have hh := total_le fun k hk => keep_charge h (z.sample_lt _ _) hk hp
  rw [total_add,total_add] at hh
  unfold more at hr
  unfold output chosen at *
  have hb := bad_pair h i j
  omega

end RangeMode.Packed.Plan
