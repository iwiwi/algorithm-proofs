module
public import Reach.DepthAdmits

@[expose] public section

/-! Returns reaching above a common subtree are in the required order in its entire traversal. Descend to the first pair of differing branches. -/
namespace Reach.DF
open Wagner Flux Tape Alg
variable {A : State} {E L : Wave.Arcs} {r s x y z u v w n : Nat}
  {X V : Type} {a b c : Branch A E} {e f : Back A E}

def Ranked (g : View A E) (r : Nat) (k : Rank) :=
  ∀ ⦃a b : Branch A E⦄, armIn r a → src a = src b → position k a < position k b →
    LR.Le (g.layout.weight a) (g.layout.weight b)

variable {k : Rank} {sides : Back A E → Bool}
namespace Tour
variable (t : Tour A E r k)
include t

theorem comes (p : allowed (plain E)) (d : Ranked t.g r k)
    (u : inRoot r e) (v : inRoot r f)
    (ord : tip k e < tip k f) {x : Nat}
    (a : anc A x (tail e)) (b : anc A x (tail f))
    (m : height e < pre A x) (n : height f < pre A x) :
    LR.Comes height t.g.layout.signs e f := by
  obtain ⟨l,g,y⟩ := t.g.arms a m
  obtain ⟨j,h,z⟩ := t.g.arms b n
  change src l = x at g
  change src j = x at h
  have eq := g.trans h.symm
  have q : below l e := y.1
  have w : below j f := z.1
  by_cases s : l=j
  · subst j
    have diff : e ≠ f := fun r => Nat.ne_of_lt ord (congrArg _ r)
    rcases q with ⟨i,c⟩|rfl
    · rcases w with ⟨_,o⟩|r
      · have u' := (t.g.parent_edge i).2.1
        rw [g] at u'
        exact comes p d u v ord c o (Nat.lt_trans m u') (Nat.lt_trans n u')
      subst l; exact False.elim (t.g.no_up f i)
    rcases w with ⟨i,_⟩|r
    · exact False.elim (t.g.no_up e i)
    exact False.elim (diff (twig_inj r))
  have early := t.sibling_order u v q w eq s ord
  exact t.g.sorted p ⟨eq,s⟩ (d (t.owner u q) eq early) y z
termination_by pre A (tail e) - pre A x
decreasing_by rw [←g]; have := c.le; omega

theorem different (u : inRoot r e) (v : inRoot r f) (m : e≠f) :
    tip k e ≠ tip k f ∧ tip k e ≠ plug k f ∧ plug k e ≠ tip k f ∧ plug k e ≠ plug k f := by
  have a : height e < pre A (tail e) := e.property.2.1
  have b : height f < pre A (tail f) := f.property.2.1
  unfold height at *
  refine ⟨mt (t.tip_inj u v) m,?_,?_,?_⟩
  · intro q
    obtain ⟨z,w⟩ := t.exactAt (t.edge u) (t.inv v) q
    rw [z,w] at a; omega
  · intro q
    obtain ⟨z,w⟩ := t.exactAt (t.inv u) (t.edge v) q
    rw [z,w] at a; omega
  intro q
  obtain ⟨z,w⟩ := t.exactAt (t.inv u) (t.inv v) q
  exact m (back_eq w z)

theorem apart_rev (u : inRoot r e) (v : inRoot r f) (m : e≠f) :
    apart k e f ↔ apart k f e := by
  obtain ⟨a,b,c,d⟩ := t.different u v m
  have := t.tip_ne u; have := t.tip_ne v
  unfold apart between; omega

end Tour

end Reach.DF
