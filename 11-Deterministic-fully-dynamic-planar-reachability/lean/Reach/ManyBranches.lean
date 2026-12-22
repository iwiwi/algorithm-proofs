module
public import Reach.ParallelNode

@[expose] public section

/-! When a marker has at least three parallel siblings, its removal preserves that node and all child arms. -/
namespace Reach.Sep
open Wagner
variable {V E : Type} {p : E → PredV V} {J A B C D : PredV E} {x y : V} {e : E} {k : Nat}
variable {K : PredV E} [Listed V] [Listed E] (d : Link p J K e)
    (z : parallel (rim p K) (topNode p J K))
include d z

omit z in
theorem Link.partition : Partition J (Child p K 2 J) :=
  children (d.toAdded.rootSide d.pair d.live) d.pair d.many

omit z in
theorem Link.branches : filled (Child p K 2 J) ∧ ¬solo (Child p K 2 J) := by
  obtain ⟨e,m⟩ := d.live
  obtain ⟨A,h,n⟩ := d.partition.cover _ m
  refine ⟨⟨_,h⟩,?_⟩
  rintro ⟨B,b⟩
  obtain ⟨f,t,v⟩ := h.below.more
  obtain ⟨C,l,k⟩ := d.partition.cover _ t
  rw [b] at h l
  exact v (Eq.trans l (Eq.symm h) ▸ k)

theorem Link.bundle_cut (a : Child p K 2 J A) (b : Child p K 2 J B)
    (v : (A ⋓ B) ⊏ J) : Tight p K 2 (A ⋓ B) := by
  have u : Child p K 2 J ⊑ topNode p J K := fun _ i => .inr i
  have pin := band_poles (T:=p e) d.top.toPartition (fun D h => by
    rw [z _ _ h (d.toAdded.marker p),d.toAdded.marker_rim d.next d.pair d.live]
    exact sub.refl _) (u _ a) (u _ b)
  have s := d.toAdded.more v.le
  exact ⟨⟨s.le,a.member.imp (fun _ m => .inl m),s.more⟩,Nat.le_trans pin.size (d.pair _ d.here)⟩

theorem Link.full_parallel (h : tri (Child p K 2 J)) :
    Node p J 2 (Child p K 2 J) ∧ parallel (rim p J) (Child p K 2 J) := by
  have x := d.partition
  have u : StrongParts p J 2 (Child p K 2 J) := by
    refine ⟨x,?_⟩
    intro A a
    obtain ⟨B,C,b,c,n,l,r⟩ := tri_at h A
    have t := touches_out x a b c r n.symm
    have m := proper_of (a.inside.join b.inside) t
    exact (d.toAdded.buried d.block d.next (band_strict x a b l) m (d.bundle_cut z a b m)).mpr
      a.solid
  have p : parallel (rim p J) (Child p K 2 J) :=
    fun _ _ a b => (d.pole z a).trans (d.pole z b).symm
  exact ⟨parallel_node u h p,p⟩

end Reach.Sep
