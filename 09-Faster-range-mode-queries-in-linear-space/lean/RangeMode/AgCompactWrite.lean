module

public import RangeMode.AgClipPages

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe Meet Thin

variable {I : Type} {e : Env I} {a : I → Band.Params} {p : I → Clip.Tile}
  {j s : I → Nat} {l : I → Items} {u : I → Tint.Family}

theorem LocalClip.countZ (h : LocalClip e a p s) (i : I) (S : Deep.Mask) :
    (p i).box.count S≤(a i).Z^2 := by
  have hx := count_le (p i).box S
  have ht := h.HZ i
  change _ ≤2*(p i).H+1 at hx
  apply Nat.le_trans _ (factorZ _ (oneZ _)); omega

theorem LocalClip.packList (h : LocalClip e a p s) (v : ItemData e a l) :
    Writes e (fun i => (p i).box.listWords ((p i).mask (l i) (s i)))
      (fun i => (p i).box.writeList ((p i).mask (l i) (s i)))
      (fun i => (a i).Z^15) (fun i => 4*(a i).Z) := by
  refine (h.pages v).join ((h.rawPages v).join ?_)
  apply Writes.pin ((h.count v).raiseZ (by decide : 11≤15))
  intro J g f hf hn
  refine (Writes.byCell (t:=fun i => (a (f i)).Z^13) hn (fun _ => Zpower_pos ..) ?_).mono ?_
  · intro K r w k hw hk _
    exact (h.pull (hf.trans hw)).encoded (v.pull (hf.trans hw)) hk
  exact fun i => Zpower_le _ (h.countZ _ _) (Nat.le_refl _)

theorem FamilyPlan.compact (h : FamilyPlan e a j u) (v : ItemData e a l)
    (hs : Know e s) (hi : ∀ i, s i<(a i).bins.seeds) :
    Writes e (fun i => (h.kit i).z.short (l i) (s i))
      (fun i => (h.kit i).z.compact (l i) (s i))
      (fun i => (a i).Z^15) (fun i => 4*(a i).Z) := by
  refine (Writes.single h.room (v.level.raiseZ (by decide))).join ?_
  apply Writes.pin (v.level.raiseZ (by decide : 5≤15))
  intro J g f hf he
  exact ((h.pull hf).tile (Know.zero _) he (hs.pull hf) (fun _ => hi _)).packList (v.pull hf)

theorem FamilyPlan.lineLimit (h : FamilyPlan e a j u) (i : I) (l : Items) (s : Nat) :
    (h.kit i).z.short l s≤(a i).Z^2 := by
  let p := (h.kit i).z.tileF l
  have hp := panel_pages p.box
  have ht := count_le p.box (p.mask l s)
  have hz : p.box.H≤(a i).Z := Nat.le_trans p.smallH (Nat.le_of_eq (a i).binsZ)
  change 1+(p.box.pages+(p.box.pages+p.box.count (p.mask l s)))≤_
  apply Nat.le_trans _ (factorZ _ (oneZ _))
  have := twoZ (a i); omega

end RangeMode.AG
