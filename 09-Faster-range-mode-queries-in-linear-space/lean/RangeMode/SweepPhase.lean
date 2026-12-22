module

public import RangeMode.SweepDebit

@[expose] public section

namespace RangeMode.Sweep
open Probe Packed Thin Digits Deep Fringe Ladder

namespace Pool

def pending (p : Pool) (s g h : Nat) :=
  p.E g h && decide (8*p.d < s * weight p.d (p.step s g h))

theorem pending_mass (p : Pool) (s g : Nat) :
    8*p.d*weight p.G (p.pending s g) ≤ s*(p.test (p.step s) g).m := by
  rw [weight,← total_scale,Test.m,sumMask,← total_scale]
  apply total_le
  intro h _
  unfold pending bit
  split
  · rename_i hx
    rw [Nat.mul_one]
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp hx
    rw [show (p.test (p.step s) g).x h = p.step s g h from funext (fun k => by simp [Test.x,test,hl])]
    exact Nat.le_of_lt (of_decide_eq_true hr)
  · simp

theorem pending_row (p : Pool) (s g : Nat) (hd : 0 < p.d) :
    2*weight p.G (p.pending s g) ≤ weight p.G (p.E g)+2*p.cost s g := by
  let x := p.test (p.step s) g
  cases he : x.fine s with
  | true =>
    have hl : (s+4)*x.m ≤ 4*(p.d*weight p.G (p.E g)) := of_decide_eq_true he
    rw [Nat.add_mul] at hl
    have hu : 8*p.d*weight p.G (p.pending s g) ≤ s*x.m := p.pending_mass _ _
    apply Nat.le_trans _ (Nat.le_add_right _ _)
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 4) hd)
    rw [Nat.mul_left_comm (4*p.d) 2,← Nat.mul_assoc 2,← Nat.mul_assoc 2,
      Nat.mul_assoc 4,show (2:Nat)*4=8 from rfl]
    omega
  | false =>
    have hc : p.cost s g = weight p.G (p.E g) := by
      change x.debit s = _
      rw [Test.debit,ite_eq_right (by simp [he])]; rfl
    have hv : weight p.G (p.pending s g) ≤ weight p.G (p.E g) :=
      count_le fun _ _ h => (Bool.and_eq_true_iff.mp h).1
    omega

theorem phase (p : Pool) (s : Nat) (hd : 0 < p.d) :
    2*(p.P*sumMask p.G p.G (p.pending s)) ≤
      p.P*sumMask p.G p.G p.E + 2*(s*((s+4)^2*p.G^2)) := by
  have he := total_le (n := p.G) (fun g _ => p.pending_row s g hd)
  rw [total_scale,total_add,total_scale] at he
  rw [Nat.mul_left_comm,sumMask,sumMask]
  apply Nat.le_trans (Nat.mul_le_mul_left _ he)
  rw [Nat.mul_add,Nat.mul_left_comm p.P 2]
  exact Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_left _ (p.sum_cost s))

def phases (p : Pool) (s : Nat) : Nat → Pool
  | 0 => p
  | i+1 =>
    let q := p.phases s i
    { p with E := q.pending s }

theorem same (p : Pool) (s i : Nat) :
    (p.phases s i).G = p.G ∧ (p.phases s i).d = p.d ∧
    (p.phases s i).P = p.P ∧ (p.phases s i).v = p.v := by
  cases i <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem fewer {p : Pool} {s i g h : Nat} (he : (p.phases s i).E g h) : p.E g h := by
  induction i with
  | zero => exact he
  | succ i ih => exact ih (Bool.and_eq_true_iff.mp he).1

theorem times (p : Pool) (s i : Nat) (hd : 0 < p.d) :
    2^i*(p.P*sumMask p.G p.G (p.phases s i).E) ≤
      p.P*p.G^2 + 2^i*(2*(s*((s+4)^2*p.G^2))) := by
  induction i with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul,Nat.pow_two]
    apply Nat.le_trans _ (Nat.le_add_right _ _)
    exact Nat.mul_le_mul_left _ (total_bound fun _ _ => Subset.weight_bound _ _)
  | succ i ih =>
    obtain ⟨hG,hD,hP,_⟩ := p.same s i
    have hx := (p.phases s i).phase s (hD.symm ▸ hd)
    rw [hG,hP] at hx
    rw [phases,Nat.pow_succ,Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left _ hx)
    rw [Nat.mul_add]
    exact Nat.le_trans (Nat.add_le_add ih (Nat.le_refl _)) (Nat.le_of_eq (by grind))

theorem assigned {p : Pool} {s i g h : Nat} (he : p.E g h) (hh : (p.phases s i).E g h = false) :
    ∃ a < i, (p.phases s a).E g h = true ∧
      s*weight p.d ((p.phases s a).step s g h) ≤ 8*p.d := by
  induction i with
  | zero => rw [phases,he] at hh; contradiction
  | succ i ih =>
    cases ha : (p.phases s i).E g h with
    | false =>
      obtain ⟨a,hl,hb⟩ := ih ha
      exact ⟨a,by omega,hb⟩
    | true =>
      refine ⟨i,Nat.lt_succ_self _,ha,?_⟩
      change (p.phases s i).pending s g h = false at hh
      simp [pending,ha,(p.same s i).2.1] at hh
      exact hh

end Pool

end RangeMode.Sweep
