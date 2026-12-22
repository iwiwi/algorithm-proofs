module
public import Reach.DepthForest

@[expose] public section

/-! Subtree order and first children. A backward edge with a lower endpoint in the order returns to a strict ancestor when the reverse arc is present. -/
namespace Reach.DF
open Alg Word
variable {I J : Type} {Γ : Env I} {Δ : Env J} {π : J → I}
  {V X Y : Type} {E L R : Wave.Arcs} {c k i j x y z p u v w : Nat}
variable {S T U A D : State} {q : Job} {r : Stack}

theorem anc.first (h : anc A x y) : has A x := h.1
theorem anc.last (h : anc A x y) : has A y := h.2.1
theorem anc.le (h : anc A x y) : pre A x ≤ pre A y := h.2.2.1
theorem anc.lt (h : anc A x y) : pre A y < post A x := h.2.2.2

namespace Forest
variable (g : Forest A E)
include g

theorem antisymm (a : anc A x y) (b : anc A y x) : x=y :=
  g.distinct a.first a.last (Nat.le_antisymm a.le b.le)

omit g in
theorem chain (_g : Forest A E) (a : anc A x z) (b : anc A y z) (u : pre A x ≤ pre A y) : anc A x y :=
  ⟨a.first,b.first,u,Nat.lt_of_le_of_lt b.le a.lt⟩

theorem chained (a : anc A x z) (b : anc A y z) : anc A x y ∨ anc A y x :=
  (Nat.le_total (pre A x) (pre A y)).imp (g.chain a b) (g.chain b a)

theorem turn (e : Wave.arc E x y) (h : has A x) (l : pre A x ≤ pre A y) :
    anc A x y := ⟨h,(g.neighbor h e).1,l,(g.neighbor h e).2⟩

theorem cover (p : child A x y) (m : anc A x z) (n : anc A z y) (h : z≠y) :
    x=z := by
  have k := (g.climb n h).1
  rw [p.2.1] at k
  exact g.antisymm m k

theorem first {z : Nat} (a : anc A x z) (n : x≠z) :
    ∃ y, child A x y ∧ anc A y z := by
  obtain ⟨k,r⟩ := g.climb a n
  by_cases h : x = par A z
  · exact ⟨z,h.symm ▸ r,g.refl a.last⟩
  obtain ⟨y,v,m⟩ := first k h
  exact ⟨y,v,g.trans m (g.parent_edge r).1⟩
termination_by pre A z
decreasing_by exact (g.parent_edge r).2.1

theorem only (p : child A x y) (q : child A x z)
    (a : anc A y v) (b : anc A z v) : y=z := by
  by_cases h : y=z
  · exact h
  rcases g.chained a b with t|t
  · exact False.elim (p.2.2 (g.cover q (g.parent_edge p).1 t h))
  exact False.elim (q.2.2 (g.cover p (g.parent_edge q).1 t (Ne.symm h)))

theorem sibling (p : child A x y) (q : child A x z) (h : y≠z) :
    post A y < pre A z ∨ post A z < pre A y := by
  have a : ¬anc A y z := fun v => h (g.only p q v (g.refl q.1))
  have b : ¬anc A z y := fun v => h (g.only p q (g.refl p.1) v)
  have v := (g.bounds p.1).2.1
  have w := (g.bounds q.1).2.1
  rcases g.compare p.1 q.1 with r|r|r|r
  · contradiction
  · exact False.elim (a ⟨p.1,q.1,Nat.le_of_lt r.1,Nat.lt_trans w r.2⟩)
  · exact False.elim (b ⟨q.1,p.1,Nat.le_of_lt r.1,Nat.lt_trans v r.2⟩)
  exact r
end Forest

end Reach.DF
