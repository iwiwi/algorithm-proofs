module
public import Reach.LiftPieces

@[expose] public section

/-! Preserve the interface of every union of parts, using the real boundary vertices as the new incidences. -/
namespace Reach.Sep
open Wagner
variable {V E : Type} {p : E → PredV V} {J A B C D : PredV E} {x y : V} {e : E} {k : Nat}
variable {L M N : PredV (PredV E)} (q : Partition J L)
include q

omit q in
theorem Partition.marked (p : E → PredV V) (x : V)
    (h : rim p J (expand M) x) : touch (rim p J) M x := by
  obtain ⟨⟨e,⟨A,m,t⟩,l⟩,⟨f,⟨j,o⟩,v⟩⟩ := h
  exact ⟨A,m,⟨_,t,l⟩,f,⟨j,fun b => o ⟨A,m,b⟩⟩,v⟩

omit q in
theorem unmark (v : touch (rim p J) M x) : touch p (expand M) x := by
  obtain ⟨A,u,⟨e,b,t⟩,_⟩ := v
  exact ⟨e,⟨_,u,b⟩,t⟩

theorem Partition.border (p : E → PredV V) (u : M ⊑ L) :
    rim (rim p J) L M = rim p J (expand M) := by
  funext x; apply propext
  constructor
  · intro w
    exact ⟨unmark w.1,by rw [←q.descend u]; exact unmark w.2⟩
  intro w
  refine ⟨Partition.marked p _ w,Partition.marked p _ ?_⟩
  rw [q.descend u,rim_rev (q.under u)]; exact w

theorem Partition.order (p : E → PredV V) (u : M ⊑ L) :
    Sep.order (rim p J) L M = Sep.order p J (expand M) := congrArg size (q.border p u)

theorem Partition.joined (r : joined p J k) : joined (rim p J) L k := by
  intro M t; rw [q.order p t.le]; exact r _ (q.lift t)

theorem Partition.tight (u : Tight (rim p J) L k M) : Tight p J k (expand M) :=
  ⟨q.lift u.toSide,by rw [←q.order p u.le]; exact u.low⟩

theorem Partition.from_tight (l : M ⊑ L) (u : Tight p J k (expand M)) :
    Tight (rim p J) L k M :=
  ⟨q.reflect l u.toSide,by rw [q.order p l]; exact u.low⟩

end Reach.Sep
