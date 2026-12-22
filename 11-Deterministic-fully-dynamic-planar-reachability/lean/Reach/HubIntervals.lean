module
public import Reach.FindHub

@[expose] public section

/-! Directions to another node are unique. The two end arms of the path between nodes cover the ground set. -/
namespace Reach.Sep
open Wagner
variable {V E : Type} {p : E → PredV V} {J A B C D : PredV E} {x y : V} {e : E} {k : Nat}

def aims (J : PredV E) (L M : PredV (PredV E)) (A : PredV E) :=
  L A ∧ ∃ B, M B ∧ J ⊟ A ⊑ B

theorem reverse_le (u : J ⊟ A ⊑ B) : J ⊟ B ⊑ A :=
  fun _ t => Classical.byContradiction fun h => t.2 (u _ ⟨t.1,h⟩)

variable {L M : PredV (PredV E)} (h : Node p J k L) (s : Node p J k M)

include h s
theorem aims_at (m : filled J) (u : L ≠ M) : ∃ A, aims J L M A := by
  obtain ⟨e,t⟩ := m
  obtain ⟨A,a,w⟩ := h.cover e t
  rcases s.sits _ (h.closed A a) with ⟨B,b,g⟩|⟨B,b,g⟩
  · rcases h.sits _ (s.closed _ b) with ⟨C,c,r⟩|⟨C,c,r⟩
    · have eq := h.unique _ _ _ a c w (r _ (g _ w))
      have f := g.anti (eq.symm ▸ r)
      exact (u (h.unique_at a s (f.symm ▸ b))).elim
    exact ⟨C,c,B,b,reverse_le r⟩
  exact ⟨A,a,B,b,g⟩

theorem one_arm (a : aims J L M A) (b : aims J L M B) : A = B := by
  by_cases e : A=B
  · exact e
  obtain ⟨u,C,v,l⟩ := a
  obtain ⟨w,D,z,r⟩ := b
  obtain ⟨f,⟨m,n⟩,t⟩ := (h.room u w (Ne.symm e)).more
  have c := s.unique _ _ f v z (l _ ⟨m,n⟩) (r _ ⟨m,t⟩)
  have d := reverse_le l
  obtain ⟨j,hj,nj⟩ := (s.closed _ v).1.outside
  have q := d _ ⟨hj,nj⟩
  exact (nj (c.symm ▸ r _ (h.opposite w u e _ q))).elim

theorem across_unique (t : Tight p J k C) (l : Across L C) (q : Across M C) : L = M := by
  apply Classical.byContradiction; intro n
  obtain ⟨A,u,B,b,r⟩ := aims_at h s (t.le.nonempty t.inside) n
  rcases l.straddles h.toPartition u with g|g
  · exact (q.flip s.toPartition).outside s.toPartition b ((between g).trans r)
  have f : C ⊑ J ⊟ A := fun _ m => ⟨t.le _ m,fun v => (g _ v).2 m⟩
  exact q.outside s.toPartition b (f.trans r)

end Reach.Sep
