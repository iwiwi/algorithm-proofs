module

public import RangeMode.AgTape

@[expose] public section

namespace RangeMode.AG
open Thin Digits Probe Packed Deep Fringe Ladder

open Tint

def kit (a : Band.Params) (d : Nat) (hd : d ≤ a.bins.r) : Clip.Kit :=
  ⟨a.bins,d,hd⟩

theorem clip_table (a : Band.Params) (d : Nat) (hd : d ≤ a.bins.r) (S : Mask) (x : Vec) :
    let p := kit a d hd
    Fine.Bounded (bits a) p.big (p.table (p.bins S x)) := by
  intro p
  apply array; intro i hi
  exact restrict _ (index_fill a S x hi d hd)

theorem clip_other (a : Band.Params) (d : Nat) (hd : d ≤ a.bins.r) (m : Vec) (S : Mask) (x : Vec) :
    let p := kit a d hd
    Fine.Bounded (bits a) (extended p) (opposite p m S x) := by
  intro p
  apply array; intro c _
  exact clip_table a d hd S _

theorem catalog (a : Band.Params) (d : Nat) (hd : d ≤ a.bins.r) (R A F : Nat) (u : Tint.Family)
    (hr : ∀ i<R, Fine.Fits (bits a) (u.route i).words) :
    let z : Catalog := ⟨kit a d hd,R,A,F⟩
    Fine.Bounded (bits a) z.words (z.write u) := by
  intro z
  simp only [Catalog.write,Catalog.words]
  apply cat
  · apply array; intro i hi; exact restrict _ (hr i hi)
  apply cat
  · have hb : z.p.base*z.p.base < lim a := by
      change 2^(2*(2^a.r))*2^(2*(2^a.r)) < _
      rw [←a.eq,←Nat.pow_add,←Nat.add_mul]
      exact zpow (by decide)
    have hm : Tint.Legal z.p (z.mods u) := Tint.legal _ _ _
    intro i _
    exact nat_word (Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt (hm i).2)
      (Nat.le_of_lt (hm (i+1)).2)) hb)
  apply cat
  · have hs : z.p.seeds < lim a := by
      change a.bins.Z^6 < _; rw [binsZ]; exact small_z (by decide)
    exact fun _ _ => nat_word (Nat.lt_trans (Tint.seed_lt ..) hs)
  apply cat
  · apply array; intro i _
    exact clip_table a d hd _ _
  apply cat
  · apply array; intro i _
    exact clip_other a d hd _ _ _
  apply array; intro i _
  exact restrict _ (tape a d hd _ _ _)

end RangeMode.AG
