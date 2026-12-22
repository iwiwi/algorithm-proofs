module

public import RangeMode.AgRim

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Ladder

variable {I : Type} {e : Env I} {p : I → Clip.Kit}
  {a b : I → Mem} {c : I → Nat}

theorem KitStats.extended (h : KitStats e p) :
    Addr e (fun i => Tint.extended (p i)) := by
  have he := h.stats.stats.room
  have hc : Addr e (fun i => (p i).base) :=
    (he.two.capProduct h.stats.stats.t he).exp he
  exact (hc.mul hc he).mul h.big he

theorem shifted_bank (p : Clip.Kit) (a b : Mem) (c j : Nat) :
    Tint.switched p a b c j =
      view a (c%(b (j/p.z.store)).toNat*p.big) j := by
  change a (_+(j/p.z.store*p.z.store+j%p.z.store))=_
  rw [Nat.div_add_mod']; rfl

theorem KitStats.switched (h : KitStats e p) (ha : Reader e a) (hb : Reader e b)
    (hc : Know e c) :
    Reader e (fun i => Tint.switched (p i) (a i) (b i) (c i)) := by
  have hs := h.idx.store.know (h.stats.stats.small.le (fun i =>
    Nat.le_trans (p i).z.store_le (Nat.pow_le_pow_right (p i).zp (by decide : 27≤64))))
  constructor
  · intro i j hj
    rw [shifted_bank]
    exact ha.tail i _ (Nat.le_trans hj (Nat.le_add_left ..))
  intro J g f j hf hj
  have hv := (hc.pull hf).mod ((hb.pull hf).nat (hj.div (hs.pull hf)))
  exact (((ha.pull hf).move (hv.addr.mul (h.pull hf).big
    (h.pull hf).stats.stats.room)).read hj).congr (fun _ => (shifted_bank ..).symm)

end RangeMode.AG
