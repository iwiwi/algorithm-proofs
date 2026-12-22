module

public import RangeMode.AgScreen

@[expose] public section

namespace RangeMode.AG
open Thin Digits Probe Packed Deep Fringe Ladder

open Meet

theorem prefix_cat {w n : Nat} {a b : Mem} (ha : Fine.Bounded w n a) (hb : Fine.Fits w b) :
    Fine.Fits w (Thin.append n a b) := by
  intro i
  rw [Thin.append]
  split
  · exact ha i (by assumption)
  exact hb _

theorem two (a : Band.Params) : 2<lim a :=
  within (i:=1) (by have := large a; omega)

theorem ZN (a : Band.Params) : a.Z≤a.N :=
  Nat.le_trans a.zB (Nat.le_trans a.BQ a.QN)

theorem shape_power {a : Band.Params} {p : Meet.Shape} (he : p.Z=a.Z) {k : Nat}
    (hk : k≤1024) : p.Z^k < lim a := by rw [he]; exact small_z hk

theorem tile_content (a : Band.Params) (p : Meet.Shape) (he : p.Z=a.Z)
    (l : Items) (s : Nat) {i : Nat} (hi : i<p.depth) :
    Fine.Bounded (bits a) (p.part i) (p.content l s i) := by
  simp only [Meet.Shape.content,Meet.Shape.part]
  have ht : 2^(p.a i) < lim a := by
    apply Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (p.slots i))
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq he) (z_small a)
  apply cat (sift_table (Nat.lt_of_le_of_lt (Meet.Shape.descriptor hi)
    (shape_power he (by decide))) (two a))
  apply cat
  · apply restrict; apply wide_array; intro g c
    exact nat_word (Nat.lt_trans (Sift.Pass.reply_small ..) ht)
  apply cat
  · apply restrict; apply wide_array; intro g c
    exact nat_word (Nat.lt_trans (Meet.Shape.req_lt _ _ hi _ _)
      (Nat.lt_of_le_of_lt (Meet.Shape.sent (Nat.le_of_lt hi)) (shape_power he (by decide))))
  apply restrict; apply wide_array; intro c u
  apply nat_word
  apply Nat.lt_trans _ ht
  apply encode_lt
  intro j _
  split
  · exact Nat.mod_lt _ (by decide)
  decide

theorem stream_wide {n w : Nat} {v : Sift.Stream} {p : Sift.Format} {S : Mask}
    (h : Sift.Fits p n S v) (hu : Sift.used n v < 2^w) (hd : p.size < 2^w) :
    Fine.Fits w (Sift.write n v) := by
  rw [←Sift.storage_eq] at hu
  apply whole hu
  intro g hg
  apply record
  · exact Nat.lt_of_le_of_lt (Nat.le_add_left _ 1)
      (Nat.lt_of_le_of_lt (storage_slot (w:=Sift.width v) hg) hu)
  exact fun i hi => Nat.lt_trans ((h _ hg).1 i hi) hd

theorem tile (a : Band.Params) (p : Meet.Shape) (he : p.Z=a.Z) (l : Items)
    (key : ∀ i, l.key i < lim a) (s : Nat) :
    Fine.Fits (bits a) (p.write l s) := by
  have hz : p.Z ≤ a.N := he ▸ ZN a
  have hn := headroom a
  apply prefix_cat
  · have hl : p.layers < lim a := by
      have := Nat.lt_of_le_of_lt p.words_le (shape_power he (by decide))
      unfold Meet.Shape.words at this; omega
    apply (Fine.table_bound hl).mpr
    exact fun _ hi => tile_content a p he l s hi
  apply prefix_cat
  · apply sift_finish
    · have ht : (p.shape p.depth).n ≤ p.P := by
        have hh : 0 < p.n p.depth := Nat.pow_pos (by decide)
        exact Nat.le_trans (Nat.le_mul_of_pos_left _ hh)
          (Nat.le_of_eq (p.circuit.span _ (Nat.le_refl _)))
      have := p.sizeP
      change _ < lim a; omega
    have := (p.shape p.depth).slots
    have := p.small
    change p.a p.depth < lim a
    have := p.slots p.depth; omega
  apply wide_cat
  · exact fun u => nat_word (key _)
  apply stream_wide (Sift.initial_ok _ _ _)
  · apply Nat.lt_of_le_of_lt (p.first_space l s)
    unfold Meet.Shape.room; have := p.num 0
    change _ < lim a; omega
  exact Nat.lt_of_le_of_lt (Meet.Shape.descriptor (Nat.zero_le _)) (shape_power he (by decide))

end RangeMode.AG
