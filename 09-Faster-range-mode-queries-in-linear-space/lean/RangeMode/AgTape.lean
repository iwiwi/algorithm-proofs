module

public import RangeMode.AgPanel

@[expose] public section

namespace RangeMode.AG
open Thin Digits Probe Packed Deep Fringe Ladder

open Clip Meet

theorem panel_pages (z : Panel) : z.pages ≤ z.H+1 :=
  Nat.succ_le_succ (Nat.div_le_self ..)

theorem count_le (z : Panel) (S : Mask) : z.count S ≤ 2*z.H+1 := by
  have hh := Nat.div_le_self z.H z.q.n
  have hs := Nat.le_trans (Nat.div_le_self (weight z.H S) z.q.a) (Subset.weight_bound _ _)
  unfold Panel.count Panel.group; omega

theorem panel_list (a : Band.Params) (p : Clip.Tile) (he : p.Z=a.Z) (S : Mask) :
    Fine.Fits (bits a) (p.box.writeList S) := by
  let z := p.box
  have hn : z.H < lim a := Nat.lt_of_le_of_lt p.smallH (by rw [he]; exact z_small a)
  apply prefix_cat
  · intro i hi
    have hh : i≤z.H/z.t := Nat.le_of_lt_succ hi
    have hu := Nat.le_trans (Nat.mul_le_mul_right z.t hh) (Nat.div_mul_le_self ..)
    exact nat_word (Nat.lt_of_le_of_lt (Nat.le_trans (Subset.weight_bound ..) hu) hn)
  apply wide_cat
  · intro i
    have hh : 2^z.t < lim a := Nat.lt_of_le_of_lt (Nat.le_of_eq he) (z_small a)
    exact nat_word (Nat.lt_trans (maskWord_lt ..) hh)
  exact fun j => nat_word (Nat.lt_trans (Panel.encode_lt ..)
    (Nat.lt_of_le_of_lt p.roomH (shape_power he (by decide))))

theorem compact (a : Band.Params) (p : Clip.Index) (he : p.Z=a.Z) (l : Items)
    (hl : p.small l) (s : Nat) : Fine.Fits (bits a) (p.compact l s) := by
  simp only [Clip.Index.compact]
  apply wide_cat
  · intro _
    have hu : 8*p.r≤p.t := (p.index 0).tall
    have hx : p.t<p.Z := (p.index 0).small
    have := z_small a
    apply nat_word
    apply Nat.lt_of_le_of_lt (Atlas.e_le hl)
    change 5*p.r<lim a; omega
  exact panel_list a (p.tileF l) he _

theorem compact_len (p : Clip.Index) (l : Items) (s : Nat) :
    p.short l s ≤ 4*p.Z+4 := by
  let t := p.tileF l
  let S := t.mask l s
  have hh : t.box.H ≤ p.Z := t.smallH
  change 1+(t.box.pages+(t.box.pages+t.box.count S)) ≤ _
  have := panel_pages t.box; have := count_le t.box S; omega

theorem tape (a : Band.Params) (d : Nat) (hd : d ≤ a.bins.r) (S : Mask) (x s : Vec) :
    let p : Clip.Kit := ⟨a.bins,d,hd⟩
    Fine.Fits (bits a) (Tint.tape p (p.bins S x) s) := by
  intro p
  have he : p.z.Z = a.Z := binsZ a
  have hu : Tint.used p (p.bins S x) s < lim a := by
    have hh : total p.groups (Tint.line p (p.bins S x) s) ≤ p.groups*(4*p.z.Z+4) := by
      rw [← total_const]
      exact total_le (fun _ _ => compact_len ..)
    have hg : p.groups≤a.N := Nat.le_trans a.bins.count_le (Nat.le_trans a.BQ a.QN)
    have ht : p.z.Z≤a.N := he ▸ ZN a
    have hw := Nat.le_trans hh (Nat.mul_le_mul hg (Nat.add_le_add_right (Nat.mul_le_mul_left 4 ht) _))
    have hp : 0 < a.N := Nat.pow_pos (by decide)
    have hx : 5*a.N ≤ 5*(a.N*a.N) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hp)
    have hl : 16*(a.N*a.N) < lim a := by
      change 2^4*(2^a.L*2^a.L)<_
      rw [←Nat.pow_add,←Nat.pow_add]
      exact within (by have := large a; omega)
    rw [Nat.mul_add,Nat.mul_left_comm a.N 4] at hw
    unfold Tint.used storage; omega
  apply whole hu
  intro i _
  exact compact a p.z he _ (bin_small p.toBundle S x i) _

end RangeMode.AG
