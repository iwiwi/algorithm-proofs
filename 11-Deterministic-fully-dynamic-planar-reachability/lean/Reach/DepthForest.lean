module
public import Reach.DepthTrace

@[expose] public section

/-! Parent paths coincide with interval containment. Adjacency is processed before a source closes, independent of its rank in the initial list. -/
namespace Reach.DF
open Alg Word
variable {I J : Type} {Γ : Env I} {Δ : Env J} {π : J → I}
  {V X Y : Type} {E L R : Wave.Arcs} {c k i j x y z p u v w : Nat}
variable {S T U A D : State} {q : Job} {r : Stack}

def roots (V : List Nat) := V.map (fun x => (x,x))

def visit (E : Wave.Arcs) (V : List Nat) := execute E (roots V)

def child (A : State) (x y : Nat) := has A y ∧ par A y = x ∧ x ≠ y

def anc (A : State) (x y : Nat) :=
  has A x ∧ has A y ∧ pre A x ≤ pre A y ∧ pre A y < post A x

structure Forest (A : State) (E : Wave.Arcs) : Prop extends Clock A where
  scan : ∀ {x}, has A x → Trace A E (pre A x+1) (next E x) (post A x)
  up : ∀ {x}, has A x → par A x ≠ x →
    has A (par A x) ∧ pre A (par A x) < pre A x ∧ Wave.arc E (par A x) x

theorem inspected (E : Wave.Arcs) (V : List Nat) : Forest (visit E V) E := by
  have c := clock E (roots V)
  have a := (complete E (roots V)).1
  have w {x} (u : has (visit E V) x) :=
    a.find c u (Nat.zero_le _) (Nat.lt_trans (c.bounds u).2.1 (c.bounds u).2.2)
  refine ⟨c,fun h => (w h).1,?_⟩
  intro x h p
  rcases (w h).2 with m|⟨i,_,j,k⟩
  · obtain ⟨t,_,q⟩ := List.mem_map.mp m
    exact False.elim (p ((congrArg Prod.fst q).symm.trans (congrArg Prod.snd q)))
  exact ⟨i,j,k⟩

theorem seeded {V : List Nat} (E : Wave.Arcs) (h : x ∈ V) : has (visit E V) x :=
  ((complete E (roots V)).1.scanned (p:=x) (List.mem_map_of_mem h)).1

namespace Forest
variable (g : Forest A E)
include g

theorem neighbor (u : has A x) (h : Wave.arc E x y) : has A y ∧ pre A y < post A x :=
  (g.scan u).scanned (next_iff.mpr ⟨rfl,h⟩)

theorem refl (u : has A x) : anc A x x := ⟨u,u,Nat.le_refl _,(g.bounds u).2.1⟩

theorem end_le (m : anc A x y) : post A y ≤ post A x := by
  obtain ⟨i,j,l,h⟩ := m
  have k := (g.bounds j).2.1
  have u := g.compare i j
  unfold separate sits at u; grind

theorem trans (m : anc A x y) (n : anc A y z) : anc A x z :=
  ⟨m.1,n.2.1,Nat.le_trans m.2.2.1 n.2.2.1,Nat.lt_of_lt_of_le n.2.2.2 (g.end_le m)⟩

theorem before (m : anc A x y) (n : x≠y) : pre A x < pre A y :=
  Nat.lt_of_le_of_ne m.2.2.1 (fun e => n (g.distinct m.1 m.2.1 e))

theorem parent_edge (q : child A x y) :
    anc A x y ∧ pre A x < pre A y ∧ Wave.arc E x y := by
  obtain ⟨h,rfl,n⟩ := q
  obtain ⟨p,r,k⟩ := g.up h n
  exact ⟨⟨p,h,Nat.le_of_lt r,(g.neighbor p k).2⟩,r,k⟩

theorem climb (m : anc A x y) (n : x≠y) :
    anc A x (par A y) ∧ child A (par A y) y := by
  have d := g.before m n
  have h := ((g.scan m.1).find g.toClock m.2.1 d m.2.2.2).2
  rcases h with t|⟨o,w,q,_⟩
  · have a := (next_iff.mp t).1
    rw [a]; exact ⟨g.refl m.1,m.2.1,a,n⟩
  have t := m.2.2.2
  exact ⟨⟨m.1,o,by omega,by omega⟩,m.2.1,rfl,fun e => Nat.ne_of_lt q (congrArg _ e)⟩

theorem descend {y : Nat} (m : anc A x y) : Path (child A) x y := by
  by_cases h : x=y
  · subst y; exact .nil
  obtain ⟨k,r⟩ := g.climb m h
  exact (descend k).step r
termination_by pre A y
decreasing_by exact (g.parent_edge r).2.1

theorem nested (p : Path (child A) x y) (m : has A x) : anc A x y := by
  induction p with
  | nil => exact g.refl m
  | step _ e ih => exact g.trans ih (g.parent_edge e).1

end Forest

end Reach.DF
