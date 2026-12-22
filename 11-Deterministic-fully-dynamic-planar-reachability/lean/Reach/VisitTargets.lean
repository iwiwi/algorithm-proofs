module
public import Reach.TraceOrder

@[expose] public section

/-! The second forest has one child for every branch, using disjoint identifier ranges for vertices and return leaves. -/
namespace Reach.DF
open Wagner Flux Tape Alg
variable {A : State} {E L : Wave.Arcs} {r s x y z u v w n : Nat}
  {X V : Type} {a b c : Branch A E} {e f : Back A E}

def real (x : Nat) := pair 0 x
def ghost (x y : Nat) := pair 1 (pair x y)
def bud (e : Back A E) := ghost (tail e) (head e)

def nextId (A : State) (x y : Nat) :=
  if pre A x < pre A y then real y else ghost x y

def target (a : Branch A E) := nextId A (src a) (dst a)
def arc (a : Branch A E) := (real (src a),target a)

theorem real_inj {x y : Nat} (h : real x = real y) : x=y := (pair_inj h).2
theorem ghost_inj {x y u v : Nat} (h : ghost x y = ghost u v) : x=u ∧ y=v :=
  pair_inj (pair_inj h).2

theorem bud_inj (h : bud e = bud f) : e=f :=
  back_eq (ghost_inj h).1 (ghost_inj h).2

theorem diff (x y u : Nat) : real x ≠ ghost y u := fun h => Nat.zero_ne_one (pair_inj h).1

theorem bud_addr (e : Back A E) : target (twig e) = bud e :=
  ite_eq_right (Nat.not_lt_of_ge (Nat.le_of_lt e.property.2.1))

namespace View
variable (g : View A E)
include g

theorem descend_id (h : child A (src a) (dst a)) : target a = real (dst a) :=
  ite_eq_left (g.parent_edge h).2.1

theorem tree_id (h : child A x y) : target (tree E h) = real y :=
  g.descend_id (a:=tree E h) h

theorem id_real (h : target a = real y) : child A (src a) y ∧ dst a = y := by
  rcases a.property with q|q
  · rw [g.descend_id (a:=a) q] at h
    rw [←real_inj h]; exact ⟨q,rfl⟩
  let e : Back A E := ⟨a.val,q⟩
  exact False.elim (diff y (tail e) (head e) (h.symm.trans (bud_addr e)))

theorem id_ghost (h : target a = bud e) : a = twig e := by
  rcases a.property with q|q
  · exact False.elim (diff _ _ _ ((g.descend_id (a:=a) q).symm.trans h :
      real (dst a) = ghost (tail e) (head e)))
  let f : Back A E := ⟨a.val,q⟩
  exact congrArg twig (bud_inj ((bud_addr f).symm.trans h))

theorem target_inj (h : target a = target b) : a=b := by
  rcases b.property with p|p
  · obtain ⟨q,v⟩ := g.id_real (h.trans (g.descend_id (a:=b) p))
    exact edge_eq (q.2.1.symm.trans p.2.1) v
  let e : Back A E := ⟨b.val,p⟩
  exact g.id_ghost (h.trans (bud_addr e))

theorem not_seed (p : Root A r) (a : Branch A E) : target a ≠ real r := by
  intro h
  have u := (g.id_real h).1
  exact u.2.2 (u.2.1.symm.trans p.2)

theorem distinct_end (a : Branch A E) : real (src a) ≠ target a :=
  fun h => (g.id_real h.symm).1.2.2 rfl

end View

end Reach.DF
