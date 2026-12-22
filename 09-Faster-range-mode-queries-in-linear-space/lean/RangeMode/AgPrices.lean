module

public import RangeMode.AgQuoteRate

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Meet Probe Ladder

variable {I : Type} {e : Env I} {a : I → Band.Params} {p : I → Meet.Shape}
  {s j x t : I → Nat} {l m : I → Items}

theorem LocalShape.zeta (h : LocalShape e a p) (hj : Know e j) (hi : ∀ i, j i≤(p i).depth) :
    Know e (fun i => Ladder.zeta (j i)) := by
  have hu := hj.add h.room.one (h.stats.depthFit.le (fun i => Nat.succ_le_succ (hi i)))
  exact (hu.div h.room.two).pow (h.stats.little
    (fun i => Nat.le_trans (zeta_le (hi i)) (Nat.le_of_lt (p i).small)))

theorem LocalShape.price (h : LocalShape e a p) (hj : Know e j) (hi : ∀ i, j i≤(p i).depth)
    (hx : Eval e x t) :
    ModVal e (fun i => 3*(p i).n (j i)*(p i).t+Ladder.zeta (j i)*x i) t :=
  (((ModVal.lit _ 3 _).mul ((h.stats.n hj).modVal _)).mul (h.stats.t.modVal _)).add
    (((h.zeta hj hi).modVal _).mul hx.modVal)

theorem Seeded.upper (h : Seeded e a p s) (u : ItemData e a l) (v : ItemData e a m)
    (hj : Know e j) (hi : ∀ i, j i≤(p i).depth) :
    Eval e (fun i => (p i).upper (l i) (m i) (s i) (j i)) (fun i => (a i).Z^11) := by
  apply Eval.casesLE hj (Know.zero e)
  · apply ((h.stats.P.cut _).eval _).congr
    intro i; rw [show j i.val=0 from Nat.eq_zero_of_le_zero i.property]; rfl
  have hf := e.on_refines (Subtype.val (p:=fun i => 0<j i))
  have hm := (hj.sub h.room.one).pull hf
  have ht := (h.pull hf).hits (u.pull hf) (v.pull hf) hm (fun i => by
    have := hi i.val
    unfold Meet.Shape.depth at this
    change j i.val-1≤(p i.val).r
    omega)
  apply ht.congr
  intro i
  exact congrArg ((p i.val).upper (l i.val) (m i.val) (s i.val))
    (Nat.sub_add_cancel (show 1≤j i.val from i.property))

theorem Seeded.prices (h : Seeded e a p s) (u : ItemData e a l) (v : ItemData e a m) :
    ModVal e (fun i => total ((p i).depth+1) ((p i).price (l i) (m i) (s i)))
      (fun i => (a i).Z^13) := by
  refine (ModVal.sum (t:=fun i => (a i).Z^11) (v:=fun i => (p i).price (l i) (m i) (s i))
    h.room (h.stats.depth.add h.room.one h.stats.depthFit) ?_).mono
    (fun i => step_by _ (Nat.le_trans (h.depthZ i) (oneZ _)) (Nat.le_refl _))
  intro J g f j hf hj hi
  have b := h.pull hf
  have hl i := Nat.le_of_lt_succ (hi i)
  exact b.price hj hl (b.upper (u.pull hf) (v.pull hf) hj hl)

theorem Seeded.quote (h : Seeded e a p s) (u : ItemData e a l) (v : ItemData e a m) :
    ModVal e (fun i => (p i).quote (l i) (m i) (s i)) (fun i => (a i).Z^13) :=
  (((ModVal.lit _ 8 _).mul (h.m.modVal _)).add (h.prices u v)).add
    ((h.stats.t.modVal _).mul ((h.hits u v h.stats.r (fun _ => Nat.le_refl _)).raiseZ
      (by decide : 11≤13)).modVal)

end RangeMode.AG
