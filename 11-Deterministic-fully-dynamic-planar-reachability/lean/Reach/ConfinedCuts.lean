module
public import Reach.SkeletonNode

@[expose] public section

/-! Witness any crossing of a proper subpiece by another subpiece inside the same tight envelope. -/
namespace Reach.Sep
open Wagner
variable {V E : Type} {p : E → PredV V} {J A B C D : PredV E} {x y : V} {e : E} {k : Nat}

theorem contained_cross (u : B ⊑ C) (a : A ⊏ C) (v : filled (J ⊟ C))
    (m : filled (A ⋒ B)) (n : filled (A ⊟ B)) (l : filled (B ⊟ A)) : Cross J A B :=
  ⟨m,n,l,v.imp (fun _ t => ⟨t.1,fun j => t.2 ((a.le.join u) _ j)⟩)⟩

theorem cut_orientation (B : PredV E) (w : A ⊏ C) (c : C ⊑ J) :
    filled ((B ⋒ C) ⊟ A) ∨ filled (((J ⊟ B) ⋒ C) ⊟ A) := by
  obtain ⟨e,u,n⟩ := w.more
  by_cases i : B e
  · exact .inl ⟨e,⟨i,u⟩,n⟩
  exact .inr ⟨e,⟨⟨c _ u,i⟩,u⟩,n⟩

theorem confine [Listed V] (r : joined p J k) (w : A ⊏ C) (c : Tight p J k C)
    (b : Tight p J k B) (q : Cross J A B) (l : filled ((B ⋒ C) ⊟ A)) :
    ∃ D, D ⊑ C ∧ Tight p J k D ∧ Cross J A D := by
  by_cases u : B ⊑ C
  · exact ⟨_,u,b,q⟩
  by_cases o : J ⊟ B ⊑ C
  · exact ⟨_,o,b.rev,q.flip (w.le.trans c.le) b.le⟩
  have m := q.base.imp (q:=A ⋒ (B ⋒ C)) (fun _ z => ⟨z.1,z.2,w.le _ z.1⟩)
  have n := q.left.imp (q:=A ⊟ (B ⋒ C)) (fun _ z => ⟨z.1,fun h => z.2 h.1⟩)
  have t : Cross J B C := by
    refine ⟨q.base.imp (fun _ z => ⟨z.2,w.le _ z.1⟩),?_,
      q.left.imp (fun _ z => ⟨w.le _ z.1,z.2⟩),?_⟩
    · apply Classical.byContradiction; intro h
      exact u (fun _ m => Classical.byContradiction fun d => h ⟨_,m,d⟩)
    apply Classical.byContradiction; intro h
    exact o (fun _ m => Classical.byContradiction fun d => h ⟨_,m.1,fun z => z.elim m.2 d⟩)
  exact ⟨_,meet_r B C,(uncross r b c t).1,contained_cross (meet_r B C) w c.outside m n l⟩

theorem inside_cross [Listed V] (r : joined p J k) (w : A ⊏ C) (c : Tight p J k C)
    (b : Tight p J k B) (q : Cross J A B) :
    ∃ D, D ⊑ C ∧ Tight p J k D ∧ Cross J A D := by
  rcases cut_orientation B w c.le with g|g
  · exact confine r w c b q g
  exact confine r w c b.rev (q.flip (w.le.trans c.le) b.le) g

theorem internal_strong [Listed V] (r : joined p J k) (w : A ⊏ C) (c : Tight p J k C)
    (u : Tight p J k A) (z : ∀ D, D ⊑ C → Tight p J k D → Nested A D) :
    strongSide p J k A := by
  refine ⟨u,?_⟩
  intro B b q
  obtain ⟨D,h,i,l⟩ := inside_cross r w c b q
  rcases z D h i with s|s|s
  · obtain ⟨e,m,n⟩ := l.left
    exact n (s _ m)
  · obtain ⟨e,m,n⟩ := l.right
    exact n (s _ m)
  obtain ⟨e,m,n⟩ := l.base; exact s _ m n

end Reach.Sep
