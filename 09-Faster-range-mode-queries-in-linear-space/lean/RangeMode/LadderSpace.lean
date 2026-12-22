module

public import RangeMode.LadderCost

@[expose] public section

namespace RangeMode.Ladder
open Probe Packed Thin Digits Deep Fringe

namespace Scale

theorem table_size (a : Scale) : a.e.Z*a.e.t ≤ a.e.N := by
  apply Nat.le_trans (Nat.mul_le_mul_left _ a.e.tiny)
  rw [← Nat.pow_two]
  exact Nat.le_trans (Scheme.d_large (by decide)) a.e.DN

theorem shelves (a : Scale) : a.series.ls ≤ 293*a.e.N := by
  have hh : total (a.e.v+1) (fun i => (a.layer i).words) ≤ 4*(73*a.e.N) := by
    apply halves
    intro i hi
    have hs := (a.row i).level_cost
    have he : (a.row i).l = i := Nat.min_eq_left (by omega)
    rw [he] at hs
    exact hs
  have hl : a.e.v+1 ≤ a.e.N := Nat.le_trans (show a.e.v+1 ≤ a.e.X from Nat.lt_two_pow_self)
    (Nat.le_trans a.XT (Nat.le_trans a.e.tiny (Nat.le_trans (by
      simpa using Scheme.d_large (e := a.e) (by decide : 1 ≤ 1024)) a.e.DN)))
  change a.e.v+1+total (a.e.v+1) (fun i => (a.layer i).words) ≤ _
  omega

theorem fine_space (a : Scale) : a.series.z.lc ≤ 7*a.e.N := by
  have hh := Scheme.shelf_size (e := a.e) (m := a.e.D*a.e.S) (Nat.le_refl _)
  change Contour.selWords a.e.t + (a.e.D*a.e.S)*Contour.rowWords (a.e.frame.Q/a.e.t) ≤ _ at hh
  rw [a.e.frame_Q,Scheme.D,Scheme.S,← Nat.pow_add] at hh
  exact hh

theorem data_space (a : Scale) (n : Nat) : a.series.size n ≤ 6*n+312*a.e.N := by
  have ha : a.d ≤ a.e.N := Nat.le_trans (Nat.le_of_add_right_le a.spare) a.e.QN
  have hb : a.e.G*a.e.B ≤ a.e.N :=
    Nat.le_trans (Nat.mul_le_mul_right _ a.e.GQ) (Nat.le_of_eq a.e.cover)
  have hh := a.shelves
  have hf := a.fine_space
  have ht : 2^a.e.t*a.e.t ≤ a.e.N := a.table_size
  have := a.page_size
  have := a.dp
  change a.d+(Jump.words n a.pages a.e.t+(a.e.G*a.e.B+(a.series.z.lc+a.series.ls))) ≤ _
  rw [Jump.words_eq]; omega

theorem header_size (a : Scale) : a.index.header ≤ a.e.N := by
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

theorem space (a : Scale) (n : Nat) : a.index.words n ≤ 11*n+903*a.e.N := by
  have hh := a.e.high_space
  have hs := a.data_space n
  have ht := a.header_size
  change n+(n+(n+(n+n)))+
    (a.e.frame.p.D+(a.e.frame.upperSize a.e.B+a.series.size n))+a.index.header ≤ _
  rw [a.e.frame_D]; omega

end Scale

end RangeMode.Ladder
