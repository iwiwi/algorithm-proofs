module

public import Diameter.Suffix

@[expose] public section

namespace Diameter.Multiple.Paths

open Planar.QCircuit PathOrder
open scoped Classical

variable {V D : Type} {A : Layout V D}
  {w : D → Int} {order : D → Nat} (P : Paths A w order)
  {s x y z : V} {d : D}

def First (z x : V) (d : D) :=
  ∃ y, y ≠ (P.tree x).root ∧ (P.tree x).parent y = x ∧ P.On x y z ∧
    d = A.rev ((P.tree x).pick y)

theorem first_exists (z x : V) : ∃ d, A.vertex d = x ∧
    (x ≠ z → P.First z x d) := by
  by_cases e : x = z
  · exact ⟨(P.tree x).pick x,(P.tree x).origin _,fun h => (h e).elim⟩
  obtain ⟨y,n,l,p⟩ := P.next_exists e
  exact ⟨A.rev ((P.tree x).pick y),l,fun _ => ⟨y,n,l,p,rfl⟩⟩

theorem first_dest (h : P.First z x d) :
    (P.tree x).depth z = (P.tree (A.End d)).depth z + 1 := by
  obtain ⟨y,n,l,p,rfl⟩ := h
  rw [Layout.End,(P.tree x).dual,(P.tree x).origin]
  have eq := (P.tree x).rise y n
  change (P.tree x).depth y = (P.tree x).depth ((P.tree x).parent y) + 1 at eq
  rw [l] at eq
  have base := (P.tree x).zero
  rw [P.root] at base
  have := P.depth p
  omega

noncomputable def reverse (z : V) : A.Tree where
  dual := (P.tree z).dual
  root := z
  pick x := (P.first_exists z x).choose
  origin x := (P.first_exists z x).choose_spec.1
  depth x := (P.tree x).depth z
  zero := by have h := (P.tree z).zero; rwa [P.root] at h
  rise x ne := P.first_dest ((P.first_exists z x).choose_spec.2 ne)

theorem first_unique (a : P.First z x d) :
    (P.reverse z).pick x = d := by
  obtain ⟨y,n,l,h,rfl⟩ := a
  have ne : x ≠ z := by
    intro eq
    subst z
    exact (P.tree x).parent_ne n (l.symm ▸ h)
  obtain ⟨v,m,k,b,e⟩ := (P.first_exists z x).choose_spec.2 ne
  have same := h.same b (by
    have a := (P.tree x).rise y n
    have c := (P.tree x).rise v m
    unfold Layout.Tree.parent at l k
    rw [l] at a
    rw [k] at c
    omega)
  subst v
  exact e

theorem turn (ne : y ≠ s) (a : (P.tree s).parent y = x) (h : P.On s y z) :
    (P.reverse z).pick x = A.rev ((P.tree s).pick y) := by
  have n := P.nonroot.mpr ne
  have before : P.On s x y := a ▸ (.child _ n .self : P.On s ((P.tree s).parent y) y)
  have diff : x ≠ y := fun e => (P.tree s).parent_ne n (by rw [a,e]; exact .self)
  have e := P.inherited before diff
  refine P.first_unique ⟨y,P.nonroot.mpr (Ne.symm diff),?_,P.suffix before h,by rw [e]⟩
  unfold Layout.Tree.parent
  rw [←e]
  exact a

theorem reverse_up (ne : y ≠ s) (h : P.On s y z) :
    (P.reverse z).Up (A.rev ((P.tree s).pick y)) := by
  have a : (P.tree s).parent y ≠ z := by
    intro e
    exact (P.tree s).parent_ne (P.nonroot.mpr ne) (by rw [e]; exact h)
  exact ⟨a,P.turn ne rfl h⟩

theorem under (h : P.On s x z) : (P.reverse z).Under x s := by
  have gen {v : V} (a : P.On s s v) (b : P.On s v z) : (P.reverse z).Under v s := by
    induction a with
    | self => exact .self
    | child y n _ ih =>
      have pre : P.On s ((P.tree s).parent y) y := .child _ n .self
      have up := P.reverse_up (P.nonroot.mp n) b
      have rev : (P.reverse z).Under y ((P.tree s).parent y) := by
        apply Layout.Tree.Under.child _ up.1
        rw [Layout.Tree.parent,up.2,Layout.End,
          (P.tree s).dual,(P.tree s).origin]
        exact .self
      exact rev.trans (ih (pre.trans b))
  exact gen (P.start s x) h

theorem branch (ne : x ≠ s) (a : P.On s x z) (occ : A.vertex d = s) :
    Branch (P.reverse z) x ((P.tree s).pick x) d := by
  refine ⟨(P.tree s).origin _,P.reverse_up ne a,?_⟩
  rw [occ]
  exact P.under ((.child _ (P.nonroot.mpr ne) .self :
    P.On s ((P.tree s).parent x) x).trans a)

end Diameter.Multiple.Paths
