module
public import Reach.PhysicalRun

@[expose] public section

/-! Amortization charges reads and writes individually. Queries trigger no rebuild and incur no potential change. -/
namespace Reach.Snapshot
open Probe Packed Wagner _root_.Reach.Sep Paths Rotation Model Cost
variable {n : Nat} {G D : Graph n} {x y : Fin n}
variable {H F : List (Op n)} {o : Op n} {L U K W : List (Key n)}

namespace State

noncomputable def probes (S : State n) (o : Op n) := 4+S.visits o*stride n

def credit (S : State n) := (46*S.history.length)*stride n

def time (n : Nat) := 4 + (51+18*(tall n+1))*stride n

theorem balance (S : State n) (o : Op n) :
    S.visits o + 46*(S.next o).history.length ≤
      46*S.history.length + (51+18*(tall n+1)) := by
  have h := visit_bound S o
  by_cases a : o.kind = .ask
  · have t : ¬ S.rebuild o := fun c => c.1 a
    rw [ite_eq_right t] at h
    rw [next,ite_eq_left a]; omega
  rw [next,ite_eq_right a]
  by_cases t : S.rebuild o
  · rw [ite_eq_left t] at h ⊢
    have u := t.2
    simp only [start,List.length_nil]; omega
  rw [ite_eq_right t] at h ⊢
  simp only [List.length_cons]; omega

theorem amortized (S : State n) (o : Op n) :
    S.probes o + (S.next o).credit ≤ S.credit + time n := by
  have e := Nat.mul_le_mul_right (stride n) (balance S o)
  rw [Nat.add_mul,Nat.add_mul] at e
  unfold probes credit time
  omega

theorem query (S : State n) {o : Op n} (a : o.kind = .ask) :
    S.probes o ≤ time n ∧ (S.next o).credit ≤ S.credit := by
  have h := amortized S o
  rw [next,ite_eq_left a] at h ⊢
  exact ⟨by omega,Nat.le_refl _⟩

end State

def growth (n k : Nat) := (logScale n)^k * radius n

theorem grow (n k : Nat) : growth n k ≤ growth n (k+1) :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by unfold logScale; omega) (Nat.le_succ k))

theorem times_growth {x y k c d : Nat} (h : x ≤ c*logScale n) (g : y ≤ d*growth n k) :
    x*y ≤ (c*d)*growth n (k+1) := by
  apply Nat.le_trans (Nat.mul_le_mul h g)
  apply Nat.le_of_eq
  unfold growth
  rw [Nat.pow_succ]
  ac_rfl

theorem first_growth (n : Nat) : growth n 1 = logScale n * radius n := by simp [growth]

theorem second_growth (n : Nat) : radius n ≤ growth n 2 := by
  have l := Nat.le_trans (grow n 0) (grow n 1)
  simpa [growth] using l

theorem width_small (n : Nat) : width n ≤ 240 * growth n 1 := by
  rw [width,first_growth,←Nat.mul_assoc 240]
  apply Nat.mul_le_mul_right
  unfold logScale; omega

theorem slot_small (n : Nat) : capacity n ≤ 482 * growth n 1 := by
  have h := width_small n
  have l : radius n ≤ growth n 1 := by simpa [growth] using grow n 0
  unfold capacity; omega

theorem label_small (n : Nat) : sigWords n ≤ 29884 * growth n 2 := by
  rw [sigWords,Nat.mul_comm]
  exact times_growth (c:=62) (by unfold logScale; omega) (slot_small n)

theorem stride_small (n : Nat) : stride n ≤ 31000 * growth n 2 := by
  have q := depth_log n
  have r := radius_pos n
  have f := width_small n
  have a := second_growth n
  have g : growth n 1 ≤ growth n 2 := grow n 1
  have j := label_small n
  have w : dirWords n ≤ 11 * growth n 1 := by
    rw [dirWords,Nat.mul_comm,first_growth,←Nat.mul_assoc]
    apply Nat.mul_le_mul_right; unfold logScale at *; omega
  unfold stride nodeWords bins
  omega

end Reach.Snapshot
