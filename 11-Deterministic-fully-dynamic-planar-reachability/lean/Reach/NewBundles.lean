module
public import Reach.ResidualGroup

@[expose] public section

/-! Newly strong pieces at a link insertion are exactly whole residual groups. Changes below one retained side are ruled out. -/
namespace Reach.Sep
open Wagner
variable {V E : Type} {p : E → PredV V} {J A B C D : PredV E} {x y : V} {e : E} {k : Nat}

variable {K : PredV E} [Listed E] [Listed V]
variable (g : Added J K e) (r : joined p J 2) (s : joined p K 2) (t : bounded p J 2)
include g r s t

theorem Added.grouping (l : A ⊏ J) (h : strongSide p K 2 A) :
    (strongSide p J 2 A ∧ Child p K 2 A = Child p J 2 A) ∨
    ∃ L, Node p J 2 L ∧ Across L A ∧ (parallel (rim p J) L ∨ serial (rim p J) L) ∧
      Child p K 2 A = project L A := by
  have k := g.frame r s l h.1
  have j := (k.same_children (sub.refl _)).symm
  by_cases v : strongSide p J 2 A
  · exact .inl ⟨v,j⟩
  obtain ⟨L,q,o⟩ := weak_node t k.old v
  exact .inr ⟨_,q,o,o.flexible q t r k.old,j.trans (o.children q)⟩

omit t [Listed E] in
theorem Added.root_change
    (n : ¬(strongSide p J 2 A ↔ strongSide p K 2 A)) :
    ∀ B, A ⊏ B → B ⊏ J → ¬ Tight p K 2 B :=
  fun _ u v a => n (g.buried r s u v a)

omit [Listed E] t in
theorem Added.lost (l : A ⊏ J) (a : strongSide p J 2 A) (h : Tight p K 2 A)
    (n : ¬strongSide p K 2 A) (c : bounded p K 2) :
    rim p J A = p e := by
  obtain ⟨B,b,u⟩ : ∃ B, Tight p K 2 B ∧ Cross K A B := by
    apply Classical.byContradiction; intro v
    exact n ⟨h,fun _ t z => v ⟨_,t,z⟩⟩
  have root := (g.drop.symm ▸ l.le : A ⊑ away K e)
  obtain ⟨D,d,w,o⟩ := orient_cross root b u
  rw [g.drop] at o
  have strict := proper_of o (w.left.imp (fun _ t => ⟨l.le _ t.1,t.2⟩))
  have z := g.origin d strict
  have union : A ⋓ D = J := by
    apply Classical.byContradiction; intro f
    exact a.2 D z ⟨w.base,w.left,w.right,(l.le.join o).diff f⟩
  have opp : J ⊟ A ⊑ D := by
    rintro x ⟨m,n⟩
    rw [←union] at m
    exact m.resolve_left n
  have y := g.frame r s l h
  have v := all_inside s h d w (fun _ m => touch_sub opp _ ((y.same.symm ▸ m : rim p J A _).2))
  have sub : rim p J A ⊑ p e := by
    intro x m
    have u : rim p K A x := y.same ▸ m
    have p₁ : touch p ((K ⊟ A) ⋒ (K ⊟ D)) x :=
      (uncross s h.rev d.rev ((w.flip h.le d.le).sym.flip d.rev.le h.le).sym).2.2 x
        ⟨u.2,(v ▸ u).2⟩
    rw [complement_join,union] at p₁
    obtain ⟨f,⟨m',n'⟩,t⟩ := p₁
    exact ((g.only _ m').resolve_left n') ▸ t
  exact sub.equal (Nat.le_trans (c _ g.here) (r _ a.1.toSide))

end Reach.Sep
