module

public import RangeMode.AgTarget

@[expose] public section

namespace RangeMode.AG
open Thin Digits Probe Packed Deep Fringe Ladder

theorem record {w : Nat} {xs : List Nat} (hl : xs.length < 2^w)
    (he : ∀ i∈xs, i<2^w) : Fine.Fits w (Packed.Plan.record xs) := by
  apply wide_cat
  · exact fun _ => nat_word hl
  exact fun i => nat_word (memberD (Nat.pow_pos (by decide)) he i)

theorem screen_d (a : Band.Params) : a.screen.U ≤ a.N := by
  change a.sim.D ≤ _
  rw [a.dim]
  exact Nat.le_trans a.dq a.QN

theorem descriptors (a : Band.Params) {i : Nat} (hi : i ≤ a.screen.rounds) :
    (a.screen.shape i).size < lim a :=
  Nat.lt_of_le_of_lt (Sweep.Screen.descriptors hi) (small_z (by decide))

theorem codes (a : Band.Params) (S : Mask) :
    Fine.Fits (bits a) (a.screen.codes S) := by
  let p := a.screen.shape 0
  let n := a.screen.n 0
  let v := a.screen.stream S
  have hp : Sift.Fits p n S v := Sift.initial_ok _ _ _
  have hw : storage n (Sift.width v) < lim a := by
    rw [Sift.storage_eq]
    have hh : Sift.used n v ≤ 3*n + a.screen.U := by
      apply Nat.le_of_mul_le_mul_right _ p.ha
      apply Nat.le_trans (Sift.size_bound hp)
      rw [Nat.add_mul]
      apply Nat.add_le_add_left
      have eq : n*p.n = a.screen.U := a.screen.span_size (Nat.zero_le _)
      rw [eq]
      exact Nat.le_trans (Subset.weight_bound _ _) (Nat.le_mul_of_pos_right _ p.ha)
    have he : n=2*a.B := rfl
    have := a.BQ; have := a.QN; have := headroom a; have := screen_d a
    omega
  apply whole hw
  intro g hg
  apply record
  · have hh := Nat.lt_of_le_of_lt (storage_slot (w:=Sift.width v) hg) hw
    exact Nat.lt_of_le_of_lt (Nat.le_add_left _ 1) hh
  exact fun i hi => Nat.lt_trans ((hp _ hg).1 i hi) (descriptors a (Nat.zero_le _))

theorem z_small (a : Band.Params) : a.Z < lim a :=
  Nat.lt_of_le_of_lt (Nat.le_trans a.zB (Nat.le_trans a.BQ a.QN)) (withinN a)

theorem patch (a : Band.Params) (p : Twin.Grid) (hs : p.s=a.screen)
    (P : Prefixes) (rev : Bool) : Fine.Fits (bits a) (p.prepare P rev) := by
  apply wide_cat
  · apply wide_array
    intro u v
    apply nat_word
    have hd : p.s.delay < lim a := by rw [hs]; exact Nat.lt_of_le_of_lt a.delay_le (z_small a)
    exact Nat.lt_of_le_of_lt (champion_le _ _) hd
  apply wide_array; intro l; apply wide_array; intro u
  rw [hs]
  exact codes a _

end RangeMode.AG
