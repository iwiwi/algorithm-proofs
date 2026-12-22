module

public import RangeMode.LadderSpeed

@[expose] public section

namespace RangeMode.Ladder
open Probe Packed Thin Digits Deep Fringe

namespace Stage

theorem overhead (s : Stage) (side : Bool) :
    (s.plan side).cells s.shape.C*s.e.Z ≤ 15*s.e.N := by
  have he := s.entry_size side
  have hp := s.H_space side
  have hm : ((s.plan side).bulk s.shape.C).costs*s.e.Z ≤ 4*s.e.N := s.pool_space
  rw [Gate.Plan.cells,Gate.Plan.area,Nat.add_mul,Nat.add_mul]
  omega

theorem table (s : Stage) : s.shape.tableSize*s.e.Z ≤ s.e.N := by
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul s.patterns s.e.tiny))
  rw [← Nat.pow_succ,← Nat.pow_succ]
  exact Nat.le_trans (Scheme.d_large (by decide)) s.e.DN

theorem listing (s : Stage) (side : Bool) :
    (s.grid side).count*2^(s.l/2) ≤ 8*s.e.N := by
  have hp : s.shape.length ≤ 2*s.e.A := by
    change s.e.A+s.b ≤ _; have := s.twice; omega
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left s.q hp))
  rw [Nat.mul_left_comm,Nat.mul_assoc 2]
  have := s.list_volume; omega

theorem grid_space (s : Stage) (side : Bool) :
    (s.grid side).words*2^(s.l/2) ≤ 24*s.e.N := by
  have h₁ := Nat.le_trans (Nat.mul_le_mul_left _ s.depth) s.table
  have h₂ := Nat.le_trans (Nat.mul_le_mul_left _ s.depth) (s.overhead side)
  have := s.listing side
  change (s.shape.tableSize + ((s.grid side).count + (s.plan side).cells s.shape.C))*_ ≤ _
  rw [Nat.add_mul,Nat.add_mul]; omega

theorem path_space (s : Stage) : s.path.lc*2^(s.l/2) ≤ 25*s.e.N := by
  have h₁ : Contour.selWords s.e.t*2^(s.l/2) ≤ s.e.N := by
    change 2^(2*s.e.t)*s.e.t*2^(s.l/2) ≤ _
    rw [Nat.mul_comm 2,Nat.pow_mul]
    apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ s.e.tiny) s.depth)
    change s.e.Z^2*s.e.Z*s.e.Z ≤ s.e.N
    rw [← Nat.pow_succ,← Nat.pow_succ]
    exact Nat.le_trans (Scheme.d_large (by decide)) s.e.DN
  have h₂ : Contour.rowWords (s.q/s.e.t) = 6*(s.q/s.e.t) := by unfold Contour.rowWords; omega
  change (Contour.selWords s.e.t+s.F*Contour.rowWords (s.q/s.e.t))*_ ≤ _
  rw [Nat.add_mul,h₂,Nat.mul_left_comm s.F,Nat.mul_assoc 6,s.path_volume]; omega

theorem level_cost (s : Stage) : s.level.words*2^(s.l/2) ≤ 73*s.e.N := by
  have := s.path_space
  have := s.grid_space true
  have := s.grid_space false
  change (s.path.lc+((s.grid false).words+(s.grid true).words))*_ ≤ _
  rw [Nat.add_mul,Nat.add_mul]; omega

end Stage

theorem halves (n : Nat) {M : Nat} {f : Nat → Nat}
    (h : ∀ i < n, f i*2^(i/2) ≤ M) : total n f ≤ 4*M := by
  match n with
  | 0 => exact Nat.zero_le _
  | 1 =>
    have hh : f 0 ≤ M := by simpa using h 0 (by decide)
    simp [total]; omega
  | n+2 =>
    have h₀ : f 0 ≤ M := by simpa using h 0 (by omega)
    have h₁ : f 1 ≤ M := by simpa using h 1 (by omega)
    have ht : total n (fun i => f (2+i)) ≤ 4*(M/2) := by
      apply halves
      intro i hi
      have hu := h (2+i) (by omega)
      rw [show (2+i)/2=i/2+1 by omega,Nat.pow_succ,← Nat.mul_assoc] at hu
      omega
    rw [Nat.add_comm n,Mix.total_plus,total,total,total]
    omega

end RangeMode.Ladder
