module

public import RangeMode.AgSize

@[expose] public section

namespace RangeMode.AG
open Thin Digits Probe Packed Deep Fringe Ladder

theorem d_small (a : Band.Params) : a.core.b.p.D < lim a := by
  change a.sim.D < _
  rw [a.dim]
  exact Nat.lt_of_le_of_lt (Nat.le_trans a.dq a.QN) (withinN a)

theorem tag_small (a : Band.Params) (P : Prefixes) (g k : Nat) :
    Dense.tagOf a.core P g k < lim a := by
  have h : a.core.b.Z*4 < lim a := by
    change a.Z*4 < _
    have := a.zB; have := a.BQ; have := a.QN; have := headroom a; omega
  unfold Dense.tagOf
  split
  · exact h
  rename_i hs
  have hh := Ref.Core.assigned (Bool.eq_false_iff.mpr hs)
  exact Nat.lt_trans (pair_lt hh.1 hh.2.1) h

theorem dense_fields (a : Band.Params) (P : Prefixes) :
    Fine.Fits (bits a) (Dense.write a.core P) := by
  have hd := d_small a
  apply wide_cat
  · apply wide_array
    exact fun g k => nat_word (tag_small a P g k)
  apply wide_cat
  · apply wide_array; intro u; apply wide_array; intro h k
    exact nat_word (Nat.lt_of_le_of_lt (champion_le _ _) hd)
  apply wide_array; intro u; apply wide_array; intro h k
  apply nat_word
  simp only [Dense.describe,Dense.atRank]
  apply memberD (Nat.pow_pos (by decide))
  intro i hi
  have hh : i < a.core.b.p.D := by simpa [Dense.sorted] using hi
  exact Nat.lt_trans hh hd

theorem dense (a : Band.Params) (P : Prefixes) :
    Fine.Bounded (bits a) (Dense.words a.core) (Dense.image a.core P) := by
  apply cat (restrict _ (dense_fields a P))
  intro i hi
  exact Nat.lt_of_le_of_lt (dense_products a P i hi) (within (by omega))

theorem bit_word (a : Band.Params) (b : Bool) : ((bit b) : Int).natAbs < 2^bits a :=
  nat_word (Nat.lt_of_le_of_lt (bit_le _) (by change 2^0<_; exact within (by omega)))

theorem backup (a : Band.Params) (p : Twin.Grid) (hs : p.s=a.screen) (P : Prefixes) :
    Fine.Fits (bits a) (p.backupWrite P) := by
  have hd : p.a.b.p.D < lim a := by rw [Twin.Grid.a,hs]; exact d_small a
  have hh : p.extra P < lim a := by
    have := a.extra_space p hs P
    have := Nat.le_mul_of_pos_right (p.extra P) a.tp
    have := withinW a; omega
  apply whole hh
  intro g hg
  apply whole (Nat.lt_of_le_of_lt (storage_slot (w:=p.backupRowSize P) hg) hh)
  intro h _
  apply wide_cat
  · exact fun _ => bit_word a _
  apply wide_array
  exact fun _ _ => nat_word (Nat.lt_of_le_of_lt (champion_le _ _) hd)

theorem engine (a : Band.Params) (p : Twin.Grid) (hs : p.s=a.screen) (P : Prefixes) :
    Fine.Bounded (bits a) (p.size P) (p.writeEngine P) := by
  apply cat _ (restrict _ (backup a p hs P))
  rw [Twin.Grid.a,hs]
  exact dense a P

theorem menus (a : Band.Params) (P : Prefixes) :
    Fine.Fits (bits a) (a.common.p.menus P) := by
  apply wide_array
  intro g k
  exact nat_word (Nat.lt_of_le_of_lt (champion_le _ _) (d_small a))

end RangeMode.AG
