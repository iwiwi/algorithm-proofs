module

public import RangeMode.ThinnerCommonSpace

@[expose] public section

namespace RangeMode.Thinner
open Probe Packed Thin Digits Deep Fringe Ladder

set_option exponentiation.threshold 1024
namespace Row

theorem path_space (s : Row) : s.path.lc*2^(s.l/2) ≤ 25*s.e.N := by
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

theorem tables (s : Row) : s.band.words*2^(s.l/2) ≤ s.e.N := by
  have hw := SparsePass.Band.words_le (s := s.band) s.common.dq
  change s.band.words ≤ s.G*s.common.Q*s.e.Z^23 at hw
  rw [s.eq_q] at hw
  apply Nat.le_trans (Nat.mul_le_mul hw s.depth)
  rw [Nat.mul_assoc,← Nat.pow_succ]
  exact s.Garea (by decide)

theorem level_cost (s : Row) : s.level.words*2^(s.l/2) ≤ 154*s.e.N := by
  have := s.path_space
  have := s.tables
  have := s.list_volume
  change (s.path.lc+(s.band.words+s.q*(32*s.B)))*_ ≤ _
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_left_comm s.q 32,Nat.mul_assoc 32]; omega

end Row

namespace Params

theorem table_size (a : Params) : a.e.Z*a.e.t ≤ a.e.N := by
  apply Nat.le_trans (Nat.mul_le_mul_left _ a.e.tiny)
  rw [← Nat.pow_two]
  exact Nat.le_trans (Scheme.d_large (by decide)) a.e.DN

theorem shelves (a : Params) : a.board.ls ≤ 617*a.e.N := by
  have hh : total (a.e.r+1) (fun i => (a.layer i).words) ≤ 4*(154*a.e.N) := by
    apply halves
    intro i hi
    have hs := (a.row i).level_cost
    have he : (a.row i).l = i := Nat.min_eq_left (by omega)
    rw [he] at hs
    exact hs
  have hl := Nat.le_trans a.room (Nat.le_trans a.BQ a.QN)
  change a.e.r+1+total (a.e.r+1) (fun i => (a.layer i).words) ≤ _
  omega

theorem fine_space (a : Params) : a.board.z.lc ≤ 7*a.e.N := by
  have h₁ : Contour.selWords a.e.t ≤ a.e.N := by
    change 2^(2*a.e.t)*a.e.t ≤ _
    rw [Nat.mul_comm 2,Nat.pow_mul]
    apply Nat.le_trans (Nat.mul_le_mul_left _ a.e.tiny)
    change a.e.Z^2*a.e.Z ≤ _
    rw [← Nat.pow_succ]
    exact Nat.le_trans (Scheme.d_large (by decide)) a.e.DN
  have h₂ : Contour.rowWords (a.Q/a.e.t) = 6*(a.Q/a.e.t) := by unfold Contour.rowWords; omega
  have hh : a.e.D*(a.Q/a.e.t) = a.e.N := by
    rw [a.eqQ,Nat.mul_div_cancel _ a.e.tp,← a.eqN,Nat.pow_two,Nat.mul_assoc]
  change Contour.selWords a.e.t+a.e.D*Contour.rowWords (a.Q/a.e.t) ≤ _
  rw [h₂,Nat.mul_left_comm,hh]; omega

theorem header_size (a : Params) : a.board.header ≤ a.e.N := by
  have hl : a.e.L+1 ≤ 2*a.e.Z := by
    have := a.e.wide
    have hh : a.e.L ≤ a.e.Z := a.e.scope
    omega
  change 4096*(a.e.L+1)^3 ≤ _
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl 3))
  rw [Nat.mul_pow,← Nat.mul_assoc]
  apply Nat.le_trans _ (Nat.le_trans (Scheme.d_large (e := a.e) (by decide : 4+3 ≤ 1024)) a.e.DN)
  rw [Nat.pow_add a.e.Z 4 3]
  apply Nat.mul_le_mul_right
  exact Nat.le_trans (by decide : 4096*2^3 ≤ 16^4) (Nat.pow_le_pow_left a.e.wide _)

theorem space (a : Params) (A : List Nat) : a.board.words A ≤ 11*A.length+655*a.e.N := by
  have ha : a.d ≤ a.e.N := Nat.le_trans a.dq a.QN
  have := a.shelves
  have := a.fine_space
  have := a.common_space A
  have := a.header_size
  have := a.dp
  have := a.cap
  have ht : 2^a.e.t*a.e.t ≤ a.e.N := a.table_size
  let n := A.length
  change n+(n+(n+(n+n)))+(a.common.p.d+
    (Jump.words n (8*(a.Q*a.B)) a.e.t+(a.board.z.lc+(a.board.ls+a.common.words A))))+a.board.header ≤ _
  rw [a.eq_d,Jump.words_eq]; omega

end Params

end RangeMode.Thinner
