module

public import RangeMode.AgCatalog

@[expose] public section

namespace RangeMode.AG
open Thin Digits Probe Packed Deep Fringe Ladder

open Sweep Band

theorem addr (a : Band.Params) (z : Strip a.common) (P : Prefixes) (rev : Bool)
    {g h : Nat} (hg : g<z.G) (hh : h<z.G) :
    z.addr P rev g h < lim a := by
  let y := z.grid.z rev
  let u := y.left g h
  let v := y.right g h
  let l := z.grid.phase P rev u v
  have hv : v < z.G := by unfold v Zone.right; split <;> assumption
  have hl : l < z.grid.s.delay+1 := Nat.lt_succ_of_le (champion_le _ _)
  have hc : y.code P l u v < z.grid.types := y.code_lt ..
  have ht : z.G≤a.screen.contexts := by
    rw [a.contexts]; exact Nat.le_mul_of_pos_right _ (Nat.pow_pos a.zp)
  exact Nat.lt_trans (pair_lt (pair_lt hl hc) hv)
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ ht) (first_index a))

theorem route (a : Band.Params) (z : Strip a.common) {P : Prefixes} (hp : a.common.a.b.Monotone P)
    (left : Bool) (e i : Nat) (hi : i<z.cat.R) :
    Fine.Fits (bits a) (z.route P left e i).words := by
  let v := i%a.common.Q
  let w := a.common.a.b.anchor v
  let g := if left then w else i/a.common.Q
  let h := if left then i/a.common.Q else w
  have hq : 0<a.common.Q := Nat.lt_of_lt_of_le a.common.a.dp a.common.dq
  have hv : v < a.common.Q := Nat.mod_lt _ hq
  have hw : w < z.G := Frame.anchor_lt hv
  have hx : i/a.common.Q < z.G := (Nat.div_lt_iff_lt_mul hq).mpr
    (by rw [Nat.mul_comm]; exact hi)
  have hg : g < z.G := by unfold g; split <;> assumption
  have hh : h < z.G := by unfold h; split <;> assumption
  have hs : z.slot left v < lim a := by
    have hu := Nat.lt_of_le_of_lt (Nat.div_le_self v z.p.u) hv
    apply Nat.lt_trans (pair_lt hu (z.prior left v).2)
    rw [a.eq_q]; have := a.QN; have := headroom a; omega
  have hc : a.common.a.cut P g h e < lim a := Nat.lt_of_lt_of_le
    (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Frame.center_lt hp a.common.a.dp g h)) (Nat.le_of_lt (withinN a))
  intro j
  unfold Tint.Link.words
  split
  · exact nat_word (addr a z P left hg hh)
  split
  · exact nat_word (addr a z P (!left) hg hh)
  split
  · exact nat_word hs
  exact nat_word hc

theorem side (a : Band.Params) (i : Nat) (hi : i<a.u)
    {P : Prefixes} (hp : a.common.a.b.Monotone P) (left : Bool) :
    let z := a.strip i hi
    Fine.Bounded (bits a) z.cells (z.side P left) := by
  intro z
  apply array; intro e _
  exact catalog a z.d z.hd z.cat.R z.cat.A z.cat.F (z.family P left e) (route a z hp left e)

theorem filters (a : Band.Params) (i : Nat) (hi : i<a.u)
    {P : Prefixes} (hp : a.common.a.b.Monotone P) :
    let z := a.strip i hi
    Fine.Bounded (bits a) z.fixed (z.filters P) := by
  intro z
  apply cat (screen a P)
  apply cat (cat (side a i hi hp true) (side a i hi hp false))
  exact cat (restrict _ (patch a z.grid rfl P false)) (restrict _ (patch a z.grid rfl P true))

end RangeMode.AG
