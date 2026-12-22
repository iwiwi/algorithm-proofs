module

public import RangeMode.AgMeet

@[expose] public section

namespace RangeMode.AG
open Thin Digits Probe Packed Deep Fringe Ladder

open Clip Meet

theorem wide_pack {w k : Nat} {f : Nat → Mem} (hp : 0<k)
    (h : ∀ i, Fine.Bounded w k (f i)) : Fine.Fits w (pack k f) :=
  fun j => h _ _ (Nat.mod_lt j hp)

theorem panel_reply (a : Band.Params) (p : Clip.Tile) (he : p.Z=a.Z)
    (x : p.box.Map) (i : Nat) {b : Nat} (hb : b<p.box.p.size) (c : Nat) :
    Fine.Fits (bits a) ((x.transition i b c).record) := by
  let z := p.box
  have hl : (x.take i c).length ≤ z.p.n := by
    rw [Panel.Map.take,Sift.row_count]
    exact Subset.weight_bound ..
  have hn : z.p.n < lim a :=
    Nat.lt_of_le_of_lt p.roomN (by rw [he]; exact z_small a)
  have hz : z.p.size < lim a :=
    Nat.lt_of_le_of_lt (Meet.Shape.descriptor (p:=p.toShape) (i:=p.d)
      (Nat.le_trans p.start (Nat.le_succ _))) (shape_power he (by decide))
  have hv : (z.p.read b ++ x.take i c).length ≤ (z.p.n+1)*z.p.a := by
    rw [List.length_append,Sift.Format.read_len,Nat.succ_mul]
    have hh : z.p.len b ≤ z.p.a := Sift.Format.len_le hb
    have := Nat.le_mul_of_pos_right z.p.n z.p.ha
    omega
  have h := fill_mag _ _ _ hv
  apply wide_cat
  · exact fun _ => nat_word (Nat.lt_trans h.1 hz)
  exact record (Nat.lt_of_le_of_lt h.2.1 hn) (fun _ hj => Nat.lt_trans (h.2.2 _ hj) hz)

theorem panel (a : Band.Params) (p : Clip.Tile) (he : p.Z=a.Z)
    (x : p.box.Map) : Fine.Fits (bits a) x.table := by
  have hx : p.box.H < lim a := Nat.lt_of_le_of_lt p.smallH (by rw [he]; exact z_small a)
  apply wide_cat
  · exact fun _ => nat_word (Nat.lt_trans (x.bound _) hx)
  have ho : 0 < p.box.one := by unfold Panel.one; omega
  have hc : 0 < p.box.codes := Nat.mul_pos p.box.hp p.box.q.sp
  apply wide_pack (Nat.mul_pos p.box.p.sp (Nat.mul_pos hc ho))
  intro i
  apply array; intro b hb
  apply array; intro c _
  exact restrict _ (panel_reply a p he x i hb c)

theorem index_fill (a : Band.Params) (S : Mask) (x : Vec) {i : Nat} (hi : i<a.bins.groups)
    (d : Nat) (hd : d ≤ a.bins.r) :
    let z : Clip.Index := ⟨a.bins.toAtlas,d,hd⟩
    Fine.Fits (bits a) (z.fill (a.bins.bins S x i)) := by
  intro z
  apply wide_cat _ (atlas a S x hi)
  apply wide_cat
  · have ht : 0<z.t := z.tp
    apply wide_pack ht
    intro s j hj
    have h : z.t < lim a := Nat.lt_trans (z.index 0).small
      (by change a.bins.Z < _; rw [binsZ]; exact z_small a)
    exact nat_word (Nat.lt_trans (Nat.lt_of_le_of_lt (Subset.weight_bound ..) hj) h)
  apply wide_array; intro e; apply wide_array; intro u; apply wide_array; intro s
  exact panel a (z.tile e u) (binsZ a) _

end RangeMode.AG
