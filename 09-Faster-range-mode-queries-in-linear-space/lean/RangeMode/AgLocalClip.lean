module

public import RangeMode.AgModuli

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Meet

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {a : I → Band.Params} {p : I → Clip.Tile} {u : I → Tint.Family}
  {s j k d : I → Nat}

structure LocalClip (e : Env I) (a : I → Band.Params) (p : I → Clip.Tile) (s : I → Nat) : Prop
    extends Seeded e a (fun i => (p i).toShape) s where
  second : Seeded e a (fun i => (p i).q) s
  start : Know e (fun i => (p i).d)

theorem LocalClip.pull (h : LocalClip e a p s) (hf : Refines e g f) :
    LocalClip g (fun i => a (f i)) (fun i => p (f i)) (fun i => s (f i)) :=
  ⟨h.toSeeded.pull hf,h.second.pull hf,h.start.pull hf⟩

theorem LocalClip.spec (h : LocalClip e a p s) : ClipStats e p :=
  ⟨h.stats,h.second.stats,h.start⟩

theorem FamilyPlan.tile (h : FamilyPlan e a j u) (hk : Know e k) (hd : Know e d)
    (hs : Know e s) (hu : ∀ i, s i<(a i).bins.seeds) :
    LocalClip e a (fun i => (h.kit i).z.tile (k i) (d i)) s :=
  ⟨⟨h.indexShape hk,hs,hu⟩,⟨h.indexShape hd,hs,hu⟩,h.stats.d⟩

theorem LocalClip.steps (h : LocalClip e a p s) :
    Know e (fun i => (p i).steps) := h.stats.depth.sub h.start

theorem LocalClip.deeper (h : LocalClip e a p s)
    (hk : Know e k) (hi : ∀ i, k i≤(p i).steps) :
    Know e (fun i => (p i).d+k i) :=
  h.start.add hk (h.stats.depthFit.le (fun i => Nat.le_succ_of_le (Clip.Tile.valid (hi i))))

theorem LocalClip.HZ (h : LocalClip e a p s) (i : I) :
    (p i).H≤(a i).Z :=
  Nat.le_trans (p i).smallH (Nat.le_of_eq (h.zeq i))

theorem LocalClip.markers (h : LocalClip e a p s) {l : I → Items} (v : ItemData e a l) :
    Scans e a (fun i => (p i).H) (fun i => (p i).mask (l i) (s i)) 9 :=
  ⟨fun hf hx _ => (h.second.pull hf).find (v.pull hf)
    (h.start.pull hf) (fun _ => (p _).start) hx⟩

theorem LocalClip.weight (h : LocalClip e a p s) {l : I → Items} (v : ItemData e a l)
    (hk : Know e k) (hi : ∀ i, k i≤(p i).H) :
    Eval e (fun i => Deep.weight (k i) ((p i).mask (l i) (s i)))
      (fun i => (a i).Z^11) :=
  (h.markers v).count h.toScalars h.HZ hk hi

theorem LocalClip.group (h : LocalClip e a p s) {l : I → Items} (v : ItemData e a l)
    (hk : Know e k) (hi : ∀ i, k i≤(p i).H) :
    Eval e (fun i => (p i).box.group ((p i).mask (l i) (s i)) (k i))
      (fun i => (a i).Z^11) := by
  refine ((hk.div h.spec.width).eval _).add ((h.weight v hk hi).div (h.spec.a.eval _)) ?_
  apply h.broad
  intro i
  have hx := Nat.le_trans (hi i) (Nat.le_trans (h.HZ i) (ZN _))
  have hu := Nat.le_trans (Nat.div_le_self _ ((p i).box.q.n)) hx
  have ht := Nat.le_trans (Nat.div_le_self _ ((p i).box.q.a))
    (Nat.le_trans (Subset.weight_bound (k i) ((p i).mask (l i) (s i))) hx)
  omega

end RangeMode.AG
