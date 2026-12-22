module
public import Reach.NodeFacing

@[expose] public section

/-! Represent a separation spanning several arms at its unique skeleton. -/
namespace Reach.Sep
open Wagner
variable {V E : Type} {p : E → PredV V} {J A B C D : PredV E} {x y : V} {e : E} {k : Nat}

variable {L M : PredV (PredV E)}

def Across (L : PredV (PredV E)) (A : PredV E) :=
  ∃ M, Side L M ∧ expand M = A ∧ properCut L M

theorem Across.flip (q : Partition J L) (l : Across L A) : Across L (J ⊟ A) := by
  obtain ⟨M,t,rfl,h⟩ := l
  exact ⟨_,t.rev,q.descend t.le,h.rev t.le⟩

theorem Across.outside (q : Partition J L) (l : Across L A) (m : L B) : ¬A ⊑ B := by
  obtain ⟨M,t,rfl,h⟩ := l
  intro v
  have sub : M ⊑ atom B := by
    intro D u
    obtain ⟨e,l⟩ := q.each _ (t.le _ u)
    exact q.unique _ _ _ (t.le _ u) m l (v _ ⟨_,u,l⟩)
  have z : solo (atom B) := ⟨B,rfl⟩
  exact h.1 ⟨B,sub.anti (z.le sub t.inside)⟩

theorem Across.covered (q : Partition J L) (l : Across L A) (m : L B)
    (a : A e) (b : B e) : B ⊑ A := by
  obtain ⟨M,t,rfl,_⟩ := l
  exact expand_of ((q.hits t.le m b).mp a)

theorem Across.straddles (q : Partition J L) (l : Across L A) (m : L B) :
    B ⊑ A ∨ B ⊑ J ⊟ A := by
  by_cases u : filled (A ⋒ B)
  · obtain ⟨e,a,b⟩ := u
    exact .inl (l.covered q m a b)
  exact .inr fun e h => ⟨q.le _ m _ h,fun v => u ⟨e,v,h⟩⟩

end Reach.Sep
