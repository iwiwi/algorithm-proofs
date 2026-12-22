module
public import Reach.ParallelBoundary

@[expose] public section

/-! Complete case distinction for inserting or deleting the reference arm at a parallel node. -/
namespace Reach.Sep
open Wagner
variable {V E : Type} {p : E → PredV V} {J A B C D : PredV E} {x y : V} {e : E} {k : Nat}

theorem complementary {L : PredV (PredV E)} (q : Partition J L)
    (n : A ≠ B) (u : L = two A B) : B = J ⊟ A := by
  have l : L ⊟ atom A = atom B := by
    funext C; apply propext; rw [u,minus,atom,atom,two]; grind
  have a : L A := by rw [u]; exact .inl rfl
  have h := q.descend (atom_sub a)
  rwa [l,expand_atom,expand_atom] at h

def parallelSplit (p : E → PredV V) (J K : PredV E) :=
  let S := Child p K 2 J
  (Node p J 2 S ∧ parallel (rim p J) S) ∨
  ∃ A, S = two A (J ⊟ A) ∧ (strongSide p J 2 A ∨
    ∃ L, Node p J 2 L ∧ serial (rim p J) L ∧ Across L A ∧
      Child p K 2 A = project L A ∧ Child p K 2 (J ⊟ A) = project L (J ⊟ A))
variable {K : PredV E} [Listed V] [Listed E] (d : Link p J K e)
    (z : parallel (rim p K) (topNode p J K))
include d z

theorem Link.parallel_split : parallelSplit p J K := by
  rcases two_or_three d.branches.1 d.branches.2 with t|⟨A,B,n,u⟩
  · exact .inl (d.full_parallel z t)
  obtain rfl := complementary d.partition n u
  refine .inr ⟨A,u,?_⟩
  by_cases f : strongSide p J 2 A
  · exact .inl f
  have l : Child p K 2 J A := by rw [u]; exact .inl rfl
  have m : Child p K 2 J (J ⊟ A) := by rw [u]; exact .inr rfl
  obtain ⟨L,q,a,r,b⟩ := d.weak_old z l f
  have h := d.toAdded.frame d.block d.next m.below m.solid.1
  exact .inr ⟨L,q,r,a,b,(h.same_children (sub.refl _)).symm.trans
    ((a.flip q.toPartition).children q)⟩

end Reach.Sep
