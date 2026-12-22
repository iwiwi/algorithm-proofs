module
public import Reach.DepthBranch

@[expose] public section

/-! The nesting law for branches at distinct owners follows from uniqueness of the first child of a path. -/
namespace Reach.DF
open Alg Word
variable {I J : Type} {Γ : Env I} {Δ : Env J} {π : J → I}
  {V X Y : Type} {E L R : Wave.Arcs} {c k i j x y z p u v w : Nat}
variable {A : State} {a b d : Branch A E} {e f : Back A E}
namespace View
variable (g : View A E)
include g

theorem through (p : below a e) (m : anc A (src a) z) (n : anc A z (tail e))
    (k : src a ≠ z) : child A (src a) (dst a) ∧ anc A (dst a) z := by
  rcases p with ⟨q,h⟩|rfl
  · refine ⟨q,?_⟩
    rcases g.chained h n with t|t
    · exact t
    by_cases r : z = dst a
    · rw [r]; exact g.refl q.1
    exact False.elim (k (g.cover q m t r))
  exact False.elim (k (g.antisymm m n))

theorem surrounds (p : below a e) (q : below b e) (k : src a ≠ src b)
    (m : anc A (src a) (src b)) : ∀ d f, src d = src b → below d f → below a f := by
  obtain ⟨u,v⟩ := g.through p m (g.ancestor q) k
  intro d f t w
  have z := g.ancestor w
  rw [t] at z
  exact .inl ⟨u,g.trans v z⟩

theorem nest (r : src a = src b) (p : below a e) (q : below b f)
    (w : below d e) (u : src d ≠ src a) :
    below d f ∨ ∀ c z, src c = src d → below c z → below a z := by
  rcases g.chained (g.ancestor w) (g.ancestor p) with h|h
  · exact .inl (g.surrounds w p u h _ _ r.symm q)
  exact .inr (g.surrounds p w (Ne.symm u) h)

def family (g : View A E) : LR.Family Nat (Branch A E) (Back A E) :=
  ⟨src,below,pre A,height,fun _ _ _ _ t _ p q _ w k => g.nest t p q w k⟩

theorem arms (h : anc A x (tail e)) (p : height e < pre A x) : g.family.arms x e := by
  by_cases m : x = tail e
  · subst x; exact ⟨twig e,rfl,self_below e,p⟩
  obtain ⟨y,u,k⟩ := g.first h m
  exact ⟨tree E u,rfl,.inl ⟨u,k⟩,p⟩

theorem stem (e : Back A E) :
    ∃ y, child A (head e) y ∧ anc A y (tail e) ∧ y ≠ tail e := by
  obtain ⟨y,p,q⟩ := g.first (g.returns e)
    (fun h => Nat.ne_of_lt e.property.2.1 (congrArg (pre A) h))
  exact ⟨y,p,q,fun h => e.property.2.2 ((congrArg (par A) h.symm).trans p.2.1)⟩

end View

end Reach.DF
