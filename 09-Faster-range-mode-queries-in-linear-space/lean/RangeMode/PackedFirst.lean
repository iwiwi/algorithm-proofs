module

public import RangeMode.PackedValues

@[expose] public section

/-! Store the first right boundary reaching a frequency in a capped row.
The sentinel Q is one past the final query boundary. -/
namespace RangeMode.Packed
open Probe Fringe Interior Digits

def threshold (Q : Nat) (v : Nat → Nat) (f : Nat) :=
  total Q (fun j => bit (decide (v j < f)))

theorem threshold_le (Q : Nat) (v : Nat → Nat) (f : Nat) : threshold Q v f ≤ Q := by
  simpa only [Nat.mul_one] using! total_bound (n := Q)
    (f := fun j => bit (decide (v j < f))) (fun _ _ => bit_le _)

theorem threshold_mono (Q : Nat) (v : Nat → Nat) {f g : Nat} (h : f ≤ g) :
    threshold Q v f ≤ threshold Q v g := by
  apply count_le
  intro j _ hj; simp only [decide_eq_true_eq] at *; omega

theorem threshold_spec {Q : Nat} {v : Nat → Nat} {j : Nat}
    (h : ∀ i k, i ≤ k → v i ≤ v k) (hj : j < Q) (f : Nat) :
    threshold Q v f ≤ j ↔ f ≤ v j := by
  constructor
  · intro ht
    apply Nat.le_of_not_gt
    intro he
    have ha : threshold (j+1) v f = j+1 := by
      have hh : total (j+1) (fun _ => 1) = j+1 := by rw [total_const,Nat.mul_one]
      apply Eq.trans _ hh
      apply total_congr; intro k hk
      have hv := h k j (by omega)
      exact bit_eq (decide_eq_true (by omega : v k < f))
    unfold threshold at ht ha
    rw [show Q = j+1+(Q-(j+1)) by omega,Mix.total_plus,ha] at ht
    omega
  · intro hv
    have he : total (Q-j) (fun k => bit (decide (v (j+k) < f))) = 0 := by
      have hh : total (Q-j) (fun _ => 0) = 0 := by rw [total_const,Nat.mul_zero]
      apply Eq.trans _ hh
      apply total_congr; intro k _
      have hy := h j (j+k) (by omega)
      simp [bit,show ¬v (j+k) < f by omega]
    unfold threshold
    rw [show Q = j+(Q-j) by omega,Mix.total_plus,he,Nat.add_zero]
    exact threshold_le j v f

namespace Plan

def first (z : Plan) (A : List Nat) (i f : Nat) :=
  threshold z.Q (Interior.raw A z.a z.b i) f

theorem first_spec {z : Plan} {A : List Nat} {i j : Nat} (hj : j < z.Q) (f : Nat) :
    z.first A i f ≤ j ↔ f ≤ Interior.raw A z.a z.b i j := by
  apply threshold_spec _ hj
  intro x y h
  have hm := peak_mono A (i*2^z.b) (Nat.mul_le_mul_right (2^z.b) h)
  unfold Interior.raw; omega

def jumps (z : Plan) (A : List Nat) : Rows := fun r u =>
  z.first A (r/z.C) (r%z.C*z.t+u+1)

theorem jumps_eq {z : Plan} {b : Nat} (hb : b < z.C) (A : List Nat) (i u : Nat) :
    z.jumps A (pair z.C i b) u = z.first A i (b*z.t+u+1) := by
  rw [jumps,pair_snd hb,pair_fst hb]

theorem jumps_mono (z : Plan) (A : List Nat) (r : Nat) {u v : Nat} (h : u ≤ v) :
    z.jumps A r u ≤ z.jumps A r v :=
  threshold_mono _ _ (Nat.add_le_add_right (Nat.add_le_add_left h _) _)

theorem jumps_mass (z : Plan) (A : List Nat) :
    total (z.Q*z.C) (Blocks.delta (z.jumps A) z.t) * z.t ≤ z.N*z.W^4 := by
  have hp : z.Q*z.Q*z.t ≤ z.N*z.W^4 := by
    rw [← Nat.pow_two,z.q2,Nat.mul_assoc,← Nat.pow_succ]
    exact Nat.mul_le_mul_left _ (Nat.le_trans (Nat.pow_le_pow_left z.tw _)
      (Nat.pow_le_pow_right z.wp (by decide)))
  apply Nat.le_trans _ hp
  apply Nat.mul_le_mul_right
  rw [Corner.grid_total]
  apply total_bound; intro i _
  have he := telescope (x := fun b => z.first A i (b*z.t+1))
    (fun b => threshold_mono _ _ (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (Nat.le_succ b)) _)) z.C
  apply Nat.le_trans _ (Nat.le_trans (Nat.le_add_left _ _)
    (Nat.le_trans (Nat.le_of_eq he) (threshold_le _ _ _)))
  apply total_le; intro b hb
  rw [Blocks.delta,jumps_eq hb,jumps_eq hb,Nat.succ_mul,Nat.add_zero]
  exact Nat.le_refl _

end Plan
end RangeMode.Packed
