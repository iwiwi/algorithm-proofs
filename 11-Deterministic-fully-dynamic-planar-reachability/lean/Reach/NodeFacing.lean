module
public import Reach.UnrootedNode

@[expose] public section

/-! Every arm can serve as the direction toward the root. -/
namespace Reach.Sep
open Wagner
variable {V E : Type} {p : E → PredV V} {J A B C D : PredV E} {x y : V} {e : E} {k : Nat}
variable {L M : PredV (PredV E)} (q : Node p J k L)
include q

theorem Node.opposite (u : L A) (v : L B) (n : B ≠ A) : B ⊑ J ⊟ A :=
  fun _ m => ⟨q.le _ v _ m,fun t => n (q.unique _ _ _ v u m t)⟩

theorem Node.room (u : L A) (v : L B) (n : B ≠ A) : B ⊏ J ⊟ A := by
  refine ⟨q.opposite u v n,?_⟩
  intro h
  exact q.third A B u v h

theorem Node.entire (u : L A) (v : L B)
    (h : C ⊑ J ⊟ A) (t : B ⊑ C) (w : strongSide p J k C) :
    C = B ∨ C = J ⊟ A := by
  rcases q.sits _ w with ⟨D,d,l⟩|⟨D,d,l⟩
  · obtain ⟨e,m⟩ := q.each _ v
    have eq := q.unique _ _ e d v (l _ (t _ m)) m
    exact .inl ((eq ▸ l : C ⊑ B).anti t)
  obtain ⟨e,m⟩ := q.each _ u
  have a : A ⊑ J ⊟ C := fun _ g => ⟨q.le _ u _ g,fun s => (h _ s).2 g⟩
  have eq := q.unique _ _ e d u (l _ (a _ m)) m
  have x : J ⊟ C = A := (eq ▸ l : J ⊟ C ⊑ A).anti a
  exact .inr (by rw [←x,back w.1.le])

theorem Node.to_child (u : L A) (v : L B) (n : B ≠ A) :
    Child p J k (J ⊟ A) B :=
  ⟨q.closed _ v,q.room u v n,fun _ t w h => (q.entire u v h.le t w).resolve_right h.ne⟩

theorem Node.from_child (u : L A) (v : Child p J k (J ⊟ A) B) : L B := by
  obtain ⟨e,m⟩ := v.member
  obtain ⟨D,d,t⟩ := q.cover _ (v.inside e m).1
  have n : D ≠ A := fun f => (v.inside _ m).2 (f ▸ t)
  have eq := v.same (q.to_child u d n) (q.closed _ u).1.rev.outside m t
  rwa [eq]

theorem Node.as_hub (u : L A) : L = hub p J k (J ⊟ A) := by
  funext B; apply propext; rw [hub,back (q.le _ u)]
  constructor
  · intro v
    by_cases n : B=A
    · exact .inl n
    exact .inr (q.to_child u v n)
  rintro (h|h)
  · rw [show B=A from h]; exact u
  exact q.from_child u h

theorem Node.unique_at (u : L A) (r : Node p J k M) (v : M A) : L=M :=
  (q.as_hub u).trans (r.as_hub v).symm

end Reach.Sep
