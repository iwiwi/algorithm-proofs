module

public import RangeMode.AgLocalClip

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe Meet

variable {I : Type} {e : Env I} {a : I → Band.Params} {p : I → Clip.Tile}
  {j k s : I → Nat} {l r f : I → Items}

theorem LocalClip.count (h : LocalClip e a p s) (v : ItemData e a f) :
    Eval e (fun i => (p i).box.count ((p i).mask (f i) (s i))) (fun i => (a i).Z^11) :=
  (h.group v h.spec.H (fun _ => Nat.le_refl _)).add (h.room.one.eval _)
    (h.spec.count (fun i => (p i).mask (f i) (s i)))

theorem LocalClip.baseCost (h : LocalClip e a p s) (v : ItemData e a f) :
    ModVal e (fun i => (p i).baseCost (f i) (s i)) (fun i => (a i).Z^13) :=
  ((((h.room.one.modVal _).add (h.steps.modVal _)).add (h.spec.n.modVal _)).add
    ((h.count v).raiseZ (by decide : 11≤13)).modVal).mul (h.stats.t.modVal _)

theorem LocalClip.limit (h : LocalClip e a p s) (u : ItemData e a l)
    (v : ItemData e a r) (w : ItemData e a f) (hk : Know e k) (hi : ∀ i, k i≤(p i).steps) :
    Eval e (fun i => (p i).limit (l i) (r i) (f i) (s i) (k i))
      (fun i => (a i).Z^11) := by
  apply Eval.casesLE hk (Know.zero e)
  · apply ((h.second.hits u w h.start (fun _ => (p _).start)).cut _).congr
    intro i; rw [show k i.val=0 from Nat.eq_zero_of_le_zero i.property]; rfl
  have hf := e.on_refines (Subtype.val (p:=fun i => 0<k i))
  have hu i := (show (k i-1)≤(p i).steps from Nat.le_trans (Nat.sub_le ..) (hi i))
  have hj := h.deeper (hk.sub h.room.one) hu
  have hl (i : {i // 0<k i}) : (p i.val).d+(k i.val-1)≤(p i.val).r :=
    Nat.le_of_lt_succ (Clip.Tile.earlier (p:=p i.val)
      (by have := i.property; have := hi i.val; omega))
  apply ((h.pull hf).hits (u.pull hf) (v.pull hf) (hj.pull hf) hl).congr
  intro i
  exact congrArg ((p i.val).limit (l i.val) (r i.val) (f i.val) (s i.val))
    (Nat.sub_add_cancel (show 1≤k i.val from i.property))

theorem LocalClip.prices (h : LocalClip e a p s) (u : ItemData e a l)
    (v : ItemData e a r) (w : ItemData e a f) :
    ModVal e (fun i => total ((p i).steps+1) ((p i).price (l i) (r i) (f i) (s i)))
      (fun i => (a i).Z^13) := by
  have hs i : (p i).steps+1≤(p i).depth+1 := Nat.succ_le_succ (Nat.sub_le ..)
  have hn := h.steps.add h.room.one (h.stats.depthFit.le hs)
  refine (ModVal.sum (t:=fun i => (a i).Z^11)
    (v:=fun i => (p i).price (l i) (r i) (f i) (s i)) h.room hn ?_).mono
    (fun i => LocalStep _ (Nat.le_trans (hs i) (h.depthZ i)))
  intro J g b k hf hk hi
  have q := h.pull hf
  have hd i := Nat.le_of_lt_succ (hi i)
  exact q.price (q.deeper hk hd) (fun _ => Clip.Tile.valid (hd _))
    (q.limit (u.pull hf) (v.pull hf) (w.pull hf) hk hd)

theorem LocalClip.bill (h : LocalClip e a p s) (u : ItemData e a l)
    (v : ItemData e a r) (w : ItemData e a f) :
    ModVal e (fun i => (p i).bill (l i) (r i) (f i) (s i)) (fun i => (a i).Z^13) :=
  ((h.baseCost w).add (h.prices u v w)).add ((h.stats.t.modVal _).mul
    ((h.hits u v h.stats.r (fun _ => Nat.le_refl _)).raiseZ (by decide : 11≤13)).modVal)

end RangeMode.AG
