module
public import Reach.SecondForest

@[expose] public section

/-! The expanded forest preserves ancestry in both directions. Each return leaf is inside precisely the subtrees containing its original tail. -/
namespace Reach.DF
open Wagner Flux Tape Alg
variable {A : State} {E L : Wave.Arcs} {r s x y z u v w n : Nat}
  {X V : Type} {a b c : Branch A E} {e f : Back A E}
variable {B : State} {H : Wave.Arcs}
namespace Second
variable (t : Second A E B H)
include t

theorem child_real (p : child A x y) : child B (real x) (real y) := by
  have h := t.edge (tree E p)
  rw [t.g.tree_id] at h
  exact h

theorem child_bud (e : Back A E) : child B (real (tail e)) (bud e) := by
  have h := t.edge (twig e)
  rw [bud_addr] at h
  exact h

theorem bud_live (e : Back A E) : has B (bud e) := (t.child_bud e).1

theorem preserved (p : anc A x y) : anc B (real x) (real y) := by
  have m := t.g.descend p
  have h := p.first
  clear p
  induction m with
  | nil => exact t.forest.refl (t.nodes h)
  | step _ e ih => exact t.forest.trans ih (t.forest.parent_edge (t.child_real e)).1

theorem lower (u : child B y z) (p : anc B x z) (n : x≠z) : anc B x y := by
  have m := (t.forest.climb p n).1
  rwa [u.2.1] at m

theorem reflects {y : Nat} (h : has A y) (m : anc B (real x) (real y)) : anc A x y := by
  by_cases p : x=y
  · subst x; exact t.g.refl h
  have u := t.forest.climb m (mt real_inj p)
  have q : par A y ≠ y := fun k => u.2.2.2 (t.root ⟨h,k⟩).2
  have v : child A (par A y) y := ⟨h,rfl,q⟩
  have d := (t.g.parent_edge v).1
  exact t.g.trans (reflects d.first (t.lower (t.child_real v) m (mt real_inj p))) d
termination_by pre A y
decreasing_by exact (t.g.parent_edge v).2.1

theorem ancestor (h : has A y) : anc B (real x) (real y) ↔ anc A x y :=
  ⟨t.reflects h,t.preserved⟩

theorem contains (e : Back A E) : anc B (real x) (bud e) ↔ anc A x (tail e) := by
  have h := t.child_bud e
  exact ⟨fun p => t.reflects (t.g.returns e).last (t.lower h p (diff _ _ _)),
    fun p => t.forest.trans (t.preserved p) (t.forest.parent_edge h).1⟩

theorem position (p : has A x) : pre B (real x) < B.2 :=
  let d := t.forest.bounds (t.nodes p)
  Nat.lt_trans d.2.1 d.2.2

theorem stamp (e : Back A E) : pre B (bud e) < B.2 :=
  let d := t.forest.bounds (t.bud_live e)
  Nat.lt_trans d.2.1 d.2.2

end Second

end Reach.DF
