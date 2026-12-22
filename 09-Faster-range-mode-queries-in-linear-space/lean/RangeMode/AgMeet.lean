module

public import RangeMode.AgTile

@[expose] public section

namespace RangeMode.AG
open Thin Digits Probe Packed Deep Fringe Ladder

open Meet Sweep

theorem binsZ (a : Band.Params) : a.bins.Z = a.Z := by
  change 2^(2^a.r)=2^a.t; rw [a.eq]

theorem bin_span (a : Band.Params) : a.bins.span < lim a := by
  rw [Bundle.span_eq]
  change a.B*(2^a.r)^4 < _
  rw [←a.eq]
  have hn : a.t^4 ≤ a.N := Nat.le_trans (Nat.pow_le_pow_left a.tiny _)
    (Nat.le_trans (a.power (by decide : 4≤1024)) (Nat.le_trans a.strong (Nat.le_trans a.BQ a.QN)))
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_trans a.BQ a.QN) hn)
    (by rw [←Nat.pow_two]; exact limbs (by decide))

theorem bin_place (a : Band.Params) (S : Mask) {i : Nat} (hi : i<a.bins.groups) (j : Nat) :
    a.bins.place S i j < lim a := by
  apply Nat.lt_of_le_of_lt _ (bin_span a)
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ hi)
  rw [Nat.succ_mul]
  exact Nat.add_le_add_left (Subset.nth_le ..) _

theorem bin_small (p : Bundle) (S : Mask) (x : Vec) (i : Nat) :
    p.small (p.bins S x i) := by
  refine ⟨Subset.weight_bound ..,?_⟩
  intro j hj
  exact Nat.lt_of_lt_of_le (pair_lt (Bundle.member hj).1 (Nat.mod_lt _ p.base_pos)) p.width_small

theorem atlas (a : Band.Params) (S : Mask) (x : Vec) {i : Nat} (hi : i<a.bins.groups) :
    Fine.Fits (bits a) (a.bins.write (a.bins.bins S x i)) := by
  apply wide_cat
  · intro _
    apply nat_word
    apply Nat.lt_of_le_of_lt (Atlas.e_le (bin_small a.bins S x i))
    change 5*a.r < lim a
    have hh : 8*a.r≤a.t := by rw [a.eq]; exact (a.bins.index 0).tall
    have := a.tiny; have := z_small a; omega
  apply wide_array; intro e; apply wide_array; intro s
  exact tile a (a.bins.index e) (binsZ a) (a.bins.bins S x i) (bin_place a S hi) _

theorem bank (a : Band.Params) (P : Prefixes) (rev : Bool) :
    Fine.Bounded (bits a) a.grid.volume (a.grid.bank P rev) := by
  apply array; intro u _
  simp only [Bundle.store,Bundle.record]
  apply array; intro i hi
  exact restrict _ (atlas a _ _ hi)

theorem first_index (a : Band.Params) : (a.screen.delay+1)*a.zone.types*a.screen.contexts < lim a := by
  rw [a.contexts]
  have hd : a.screen.delay+1 ≤ a.Z^2 := by
    have hb : 2 ≤ a.Z := Nat.le_trans (by decide) a.screen.wide
    have := Nat.mul_le_mul_left a.Z hb
    have := a.delay_le
    rw [Nat.pow_two]; omega
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul hd a.patterns))
  rw [← Nat.pow_add,←Nat.mul_assoc,Nat.mul_comm _ a.G,Nat.mul_assoc,←Nat.pow_add]
  have hx := Nat.le_trans (a.power (by decide : 2+19+8≤1024)) (Nat.le_trans a.strong (Nat.le_trans a.BQ a.QN))
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_trans a.g_le a.QN) hx)
    (by rw [←Nat.pow_two]; exact limbs (by decide))

theorem bank_address (a : Band.Params) (P : Prefixes) (rev : Bool)
    {g h : Nat} (hg : g<a.grid.G) (hh : h<a.grid.G) (z : Nat) :
    a.grid.address P rev g h z < lim a := by
  let p := a.grid
  let u := (p.z rev).left g h
  let v := (p.z rev).right g h
  let l := p.phase P rev u v
  let c := p.a.cut P g h z
  let m := p.s.modulus P g h c
  let t := p.s.salt P 0 g h c
  have hv : v < p.G := by unfold v Zone.right; split <;> assumption
  have hm : 0 < m ∧ m < p.s.rad := mod_range p.s.ηp _ _ _ _
  have hi := Nat.lt_trans (Nat.mod_lt c hm.1) hm.2
  have ht : t < p.s.seeds := seed_bound ..
  have hc : p.s.code v m (c%m) t < p.s.contexts :=
    pair_lt (pair_lt (pair_lt hv hm.2) hi) ht
  have hd : (p.z rev).code P l u v < p.types := (p.z rev).code_lt ..
  have hl : l < p.s.delay+1 := Nat.lt_succ_of_le (champion_le _ _)
  exact Nat.lt_trans (pair_lt (pair_lt hl hd) hc) (first_index a)

theorem desk (a : Band.Params) (P : Prefixes) :
    Fine.Bounded (bits a) a.grid.words (a.grid.write P) := by
  apply cat _ (cat (bank a P true) (bank a P false))
  apply array; intro g hg; apply array; intro h hh; apply array; intro z _
  intro i _
  unfold Twin.Grid.ticket
  split
  · exact nat_word (bank_address a P true hg hh z)
  split
  · exact nat_word (bank_address a P false hg hh z)
  have hs : a.bins.seeds < lim a := by rw [Atlas.seeds,binsZ]; exact small_z (by decide)
  exact nat_word (Nat.lt_trans (Bundle.seed_lt ..) hs)

end RangeMode.AG
