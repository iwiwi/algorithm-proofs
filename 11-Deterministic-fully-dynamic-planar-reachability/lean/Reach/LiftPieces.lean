module
public import Reach.EdgePartition

@[expose] public section

/-! Lifting sets from the quotient to the underlying edges commutes with Boolean operations. -/
namespace Reach.Sep
open Wagner
variable {V E : Type} {p : E → PredV V} {J A B C D : PredV E} {x y : V} {e : E} {k : Nat}
variable {L M N : PredV (PredV E)} (q : Partition J L)
include q

theorem Partition.full : expand L = J := by
  refine sub.anti ?_ q.cover
  rintro e ⟨A,h,t⟩
  exact q.le _ h _ t

theorem Partition.under (u : M ⊑ L) : expand M ⊑ J := by
  rw [←q.full]; exact expand_mono u

theorem Partition.hits (u : M ⊑ L) (h : L A) (a : A e) :
    expand M e ↔ M A := by
  constructor
  · rintro ⟨B,f,t⟩
    exact (q.unique _ _ _ (u _ f) h t a) ▸ f
  exact fun l => ⟨_,l,a⟩

theorem Partition.recover (u : M ⊑ L) : project L (expand M) = M := by
  refine sub.anti ?_ (fun A t => ⟨u _ t,expand_of t⟩)
  rintro A ⟨v,t⟩
  obtain ⟨e,a⟩ := q.each _ v
  exact (q.hits u v a).mp (t _ a)

theorem Partition.inj (u : M ⊑ L) (v : N ⊑ L) (e : expand M = expand N) : M = N := by
  rw [←q.recover u,e,q.recover v]

theorem Partition.minus (u : M ⊑ L) (v : N ⊑ L) :
    expand (M ⊟ N) = expand M ⊟ expand N := by
  funext e; apply propext
  constructor
  · rintro ⟨A,⟨l,t⟩,a⟩
    exact ⟨⟨_,l,a⟩,fun h => t ((q.hits v (u _ l) a).mp h)⟩
  rintro ⟨⟨A,l,t⟩,w⟩
  exact ⟨_,⟨l,fun h => w ⟨_,h,t⟩⟩,t⟩

theorem Partition.cap (u : M ⊑ L) (v : N ⊑ L) :
    expand (M ⋒ N) = expand M ⋒ expand N := by
  funext e; apply propext
  constructor
  · rintro ⟨A,⟨l,t⟩,w⟩
    exact ⟨⟨_,l,w⟩,⟨_,t,w⟩⟩
  rintro ⟨⟨A,l,t⟩,w⟩
  exact ⟨_,⟨l,(q.hits v (u _ l) t).mp w⟩,t⟩

theorem Partition.descend (h : M ⊑ L) : expand (L ⊟ M) = J ⊟ expand M := by
  rw [q.minus (sub.refl L) h,q.full]

theorem Partition.filled (u : M ⊑ L) (v : filled M) : filled (expand M) := by
  obtain ⟨A,t⟩ := v
  exact (expand_of t).nonempty (q.each _ (u _ t))

theorem Partition.lift (u : Side L M) : Side J (expand M) := by
  refine ⟨q.under u.le,q.filled u.le u.inside,?_⟩
  rw [←q.descend u.le]
  exact q.filled (drop _ _) u.outside

theorem Partition.reflect (l : M ⊑ L) (u : Side J (expand M)) : Side L M :=
  ⟨l,expand_filled u.inside,expand_filled (by rw [q.descend l]; exact u.outside)⟩

theorem Partition.cross (u : M ⊑ L) (v : N ⊑ L) (h : Cross J (expand M) (expand N)) :
    Cross L M N := by
  refine ⟨expand_filled ?_,expand_filled ?_,expand_filled ?_,expand_filled ?_⟩
  · rw [q.cap u v]; exact h.base
  · rw [q.minus u v]; exact h.left
  · rw [q.minus v u]; exact h.right
  rw [q.descend (u.join v),expand_join]; exact h.far

end Reach.Sep
