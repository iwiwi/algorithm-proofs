module
public import Reach.NodeRange

@[expose] public section

/-! Locate every separation that does not itself define a tree edge. -/
namespace Reach.Sep
open Wagner
variable {V E : Type} {p : E → PredV V} {J A B C D : PredV E} {x y : V} {e : E} {k : Nat}

variable {L M : PredV (PredV E)}

theorem across_of (q : StrongParts p J k L) (u : Tight p J k A) (n : ¬strongSide p J k A)
    (e : expand M = A) (m : M ⊑ L) : Across L A := by
  have t := q.reflect m (e.symm ▸ u.toSide)
  refine ⟨M,t,e,?_,?_⟩
  · rintro ⟨B,h⟩
    rw [h] at m e; rw [expand_atom] at e
    exact n (e ▸ q.closed _ (m _ rfl))
  rintro ⟨B,h⟩
  have l : L B := (show (L ⊟ M) B from by rw [h]; exact rfl).1
  have v : B = J ⊟ A := by rw [←expand_atom B,←h,q.descend m,e]
  have b : strongSide p J k (J ⊟ A) := v ▸ q.closed _ l
  have a := b.rev
  rw [back u.le] at a; exact n a

theorem strict_root [Listed V] (t : bounded p J k) (a : Tight p J k A) :
    ∃ B, strongSide p J k B ∧ A ⊑ B := by
  obtain ⟨e,m,n⟩ := a.outside
  have u := root_cover a.le n
  exact ⟨_,(single_strong t m (u.nonempty a.inside)).rev,u⟩

theorem weak_node [Listed V] [Listed E] (t : bounded p J k) (a : Tight p J k A)
    (n : ¬strongSide p J k A) : ∃ L, Node p J k L ∧ Across L A := by
  obtain ⟨B,s,u⟩ := strict_root t a
  let P := fun C => strongSide p J k C ∧ A ⊑ C
  obtain ⟨C,_,⟨h,l⟩,w⟩ := lower_exists (A:=B) (P:=P) ⟨s,u⟩
  have f : A ⊏ C := ⟨l,fun e => n (e.symm ▸ h)⟩
  have v := nonsolo_above f a.inside
  have q := hub_node h t v
  let M := project (hub p J k C) A
  refine ⟨_,q,across_of q.toStrongParts a n (M:=M) ?_ (fun _ i => i.1)⟩
  refine sub.anti ?_ ?_
  · rintro e ⟨D,⟨_,i⟩,m⟩
    exact i _ m
  intro e m
  obtain ⟨D,g,i⟩ := child_at h t v (l e m)
  have z := g.solid.nested a g.inside l h.1.outside
  rcases z with d|d|d
  · exact ⟨_,⟨.inr g,d⟩,i⟩
  · exact (w D g.below ⟨g.solid,d⟩).elim
  exact (d _ i m).elim

theorem Across.weak (h : Node p J k L) (u : Across L A) : ¬strongSide p J k A := by
  intro a
  rcases h.sits _ a with ⟨B,m,l⟩|⟨B,m,l⟩
  · exact u.outside h.toPartition m l
  exact (u.flip h.toPartition).outside h.toPartition m l

end Reach.Sep
