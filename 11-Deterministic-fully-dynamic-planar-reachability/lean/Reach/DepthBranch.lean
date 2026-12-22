module
public import Reach.DepthChain
public import Reach.ForkRun

@[expose] public section

/-! The branches at a vertex are its tree children and its own nontree returns. Loops do not appear in the underlying undirected graph. -/
namespace Reach.DF
open Alg Word
variable {I J : Type} {Γ : Env I} {Δ : Env J} {π : J → I}
  {V X Y : Type} {E L R : Wave.Arcs} {c k i j x y z p u v w : Nat}

structure View (A : State) (E : Wave.Arcs) : Prop extends Forest A E where
  source : ∀ {x y}, Wave.arc E x y → has A x
  symm : ∀ {x y}, Wave.arc E x y → Wave.arc E y x

def back (A : State) (E : Wave.Arcs) (x y : Nat) :=
  Wave.arc E x y ∧ pre A y < pre A x ∧ par A x ≠ y

def branch (A : State) (E : Wave.Arcs) (x y : Nat) := child A x y ∨ back A E x y

abbrev Back (A : State) (E : Wave.Arcs) := {e : Nat × Nat // back A E e.1 e.2}
abbrev Branch (A : State) (E : Wave.Arcs) := {a : Nat × Nat // branch A E a.1 a.2}

variable {A : State} {a b d : Branch A E} {e f : Back A E}

def src (a : Branch A E) := a.val.1
def dst (a : Branch A E) := a.val.2
def tail (e : Back A E) := e.val.1
def head (e : Back A E) := e.val.2
def height (e : Back A E) := pre A (head e)
def twig (e : Back A E) : Branch A E := ⟨e.val,.inr e.property⟩
def tree {x y : Nat} (E : Wave.Arcs) (p : child A x y) : Branch A E := ⟨(x,y),.inl p⟩

def below (a : Branch A E) (e : Back A E) :=
  (child A (src a) (dst a) ∧ anc A (dst a) (tail e)) ∨ a = twig e

theorem edge_eq (p : src a = src b) (q : dst a = dst b) : a=b := Subtype.ext (Prod.ext p q)
theorem back_eq (p : tail e = tail f) (q : head e = head f) : e=f := Subtype.ext (Prod.ext p q)
theorem self_below (e : Back A E) : below (twig e) e := .inr rfl
theorem twig_inj (h : twig e = twig f) : e=f := Subtype.ext (congrArg (fun a : Branch A E => a.val) h)

namespace View
variable (g : View A E)
include g

theorem returns (e : Back A E) : anc A (head e) (tail e) :=
  g.turn (g.symm e.property.1) (g.source (g.symm e.property.1)) (Nat.le_of_lt e.property.2.1)

theorem arm (a : Branch A E) : Wave.arc E (src a) (dst a) :=
  a.property.elim (fun h => (g.parent_edge h).2.2) And.left

theorem from_arm (a : Branch A E) : has A (src a) := g.source (g.arm a)
theorem to_arm (a : Branch A E) : has A (dst a) := g.source (g.symm (g.arm a))

theorem no_up (e : Back A E) : ¬ child A (tail e) (head e) :=
  fun p => Nat.lt_asymm e.property.2.1 (g.parent_edge p).2.1

theorem ancestor (p : below a e) : anc A (src a) (tail e) := by
  rcases p with ⟨h,k⟩|rfl
  · exact g.trans (g.parent_edge h).1 k
  exact g.refl (g.returns e).last

theorem at_owner (p : below a e) (h : src a = tail e) : a=twig e := by
  rcases p with ⟨q,k⟩|t
  · rw [←h] at k
    exact False.elim (q.2.2 (g.antisymm (g.parent_edge q).1 k))
  exact t

theorem same (p : below a e) (q : below b e) (h : src a = src b) : a=b := by
  rcases p with ⟨p,r⟩|rfl
  · rcases q with ⟨q,t⟩|t
    · exact edge_eq h (g.only p (h.symm ▸ q) r t)
    rw [t] at h; exact (g.at_owner (.inl ⟨p,r⟩) h).trans t.symm
  exact (g.at_owner q h.symm).symm

end View

end Reach.DF
