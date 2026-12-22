module

public import RangeMode.AgSift

@[expose] public section

namespace RangeMode.AG
open Thin Digits Probe Packed Deep Fringe Ladder

open Sweep

theorem zpow {a : Band.Params} {k : Nat} (h : k≤1024) : 2^(k*a.t)<lim a := by
  rw [Nat.mul_comm,Nat.pow_mul]
  exact small_z h

theorem listings (a : Band.Params) (P : Prefixes) :
    Fine.Fits (bits a) (a.screen.listings P) := by
  apply wide_array; intro g; apply wide_array; intro h; apply wide_array; intro z
  let c := a.screen.a.cut P g h z
  let m := a.screen.modulus P g h c
  have hm : 0<m ∧ m<a.screen.rad := mod_range a.screen.ηp _ _ _ _
  have hu : m<lim a := Nat.lt_trans hm.2 (zpow (by decide))
  simp only [Screen.constants]
  apply wide_cat
  · intro j
    dsimp only
    split
    · exact nat_word hu
    exact nat_word (Nat.lt_trans (Nat.mod_lt c hm.1) hu)
  intro i
  apply nat_word
  have he : a.screen.seeds < lim a := by
    change 2^(2*(2*a.t))<_
    rw [←Nat.mul_assoc]
    exact zpow (by decide)
  exact Nat.lt_trans (seed_bound ..) he

theorem screen_rows (a : Band.Params) (P : Prefixes) {i : Nat} (hi : i<a.screen.rounds)
    (side : Bool) : Fine.Fits (bits a) (a.screen.rows P i side) := by
  apply wide_array; intro q; apply wide_array; intro g c
  exact nat_word (Nat.lt_trans (Sift.Pass.reply_small ..)
    (Nat.lt_of_le_of_lt (Screen.replies hi) (small_z (by decide))))

theorem screen_stage (a : Band.Params) (P : Prefixes) {i : Nat} (hi : i<a.screen.rounds) :
    Fine.Bounded (bits a) (a.screen.space i) (a.screen.block P i) := by
  apply cat (sift_table (descriptors a hi) _)
  · exact cat (restrict _ (screen_rows a P hi _)) (restrict _ (screen_rows a P hi _))
  have hm : 2^1<lim a := within (by have := large a; omega)
  exact hm

theorem screen (a : Band.Params) (P : Prefixes) :
    Fine.Bounded (bits a) a.screen.words (a.screen.write P) := by
  apply cat (restrict _ (listings a P))
  apply cat
  · have hs : a.screen.words < lim a :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_mul_of_pos_right _ a.tp) a.screen_size)
        (by have := withinW a; omega)
    have hh : a.screen.parts < lim a := by unfold Screen.words at hs; omega
    apply (Fine.table_bound hh).mpr
    exact fun _ hi => screen_stage a P hi
  apply sift_finish
  · have hp : 0 < a.screen.n a.screen.rounds := a.bp
    have hl := Nat.le_mul_of_pos_left (a.screen.shape a.screen.rounds).n hp
    rw [a.screen.span_size (Nat.le_refl _)] at hl
    have := screen_d a; have := headroom a
    change _ < lim a; omega
  have hl : 1+(a.screen.shape a.screen.rounds).a ≤ a.Z := a.screen.small_length _
  exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ 1) hl) (z_small a)

end RangeMode.AG
