module

public import Diameter.StarFlow

@[expose] public section

namespace Diameter.Cluster

open Planar.QCircuit
open scoped Classical

variable {V D F : Type} {A : Layout V D} {face : D → F} {n h f : Nat}
  {t : A.Tree} {b : (A.mirror face).Tree} {node : F → Row D F}
  {y : F} {w : D → Int}

theorem sum_filter (p : D → Bool) (v : D → Int) (ds : List D) :
    add (ds.filter p) v = add ds (fun d => if p d then v d else 0) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [List.filter_cons,cons]
    split
    next h => rw [cons,ih]
    next => rw [Int.zero_add,ih]

variable [DecidableEq V]

theorem Stars.residual_sum (s : Stars b node) (I : Index D h)
    (good : A.Valid face) (pair : Layout.Pair t b) (sk : Skew A w) (ne : y ≠ b.root) :
    score (residual A (treeSum t w) w) (node y) = around I face w y := by
  let p (d : D) := decide (b.on d ∧ face d = y)
  have perm : (node y).rim.Perm (I.list.filter p) := by
    apply perm_of_unique (s.unique y ne) (I.unique.filter _)
    intro d
    rw [s.mem y ne,List.mem_filter]
    simp only [p,I.all,true_and,Layout.mirror]
    exact ⟨fun h => decide_eq_true h,fun h => of_decide_eq_true h⟩
  rw [score,add_perm perm,sum_filter,←residual_around good I (treeSum t w) w y]
  apply sum_ext
  intro d _
  simp only [p,decide_eq_true_eq]
  by_cases on : b.on d
  · simp [on]
  have outside := (pair.other d).mp on
  simp [on,residual_zero good sk outside]

end Diameter.Cluster

namespace Diameter.Polygon
open Planar.QCircuit Cluster TimeLine

variable {V D F : Type} {B : Disk V D F} {P : Ports D} {o : D} {t : B.A.Tree}
  {xs : List (Row D F)} {h : Nat}

def Census (B : Disk V D F) (t : B.A.Tree) (o : D) (xs : List (Row D F)) :=
  ∃ b : (B.A.mirror B.face).Tree, ∃ node : F → Row D F, ∃ vs : List F,
    Layout.Pair t b ∧ b.root = B.out ∧ Stars b node ∧ Cluster.Listing b vs ∧
    (∀ d, b.on d → B.face d = B.out → d = o) ∧ xs.Perm (vs.map node)

theorem Census.valid (c : Census B t o xs) (rev : P.rev = B.A.rev) :
    Valid P o xs ∧ Short 0 xs ∧ xs.length < B.f := by
  obtain ⟨b,node,vs,_,root,star,l,only,p⟩ := c
  have v := star.valid l B.S.faces (P:=P) rev
    (fun d h eq => only d h (eq.trans root))
  refine ⟨v.perm p.symm,fun x m => star.short l _ (p.mem_iff.mp m),?_⟩
  have ne : b.root ∉ vs := fun m => (l.mem _).mp m rfl
  have a := (List.nodup_cons.mpr ⟨ne,l.once⟩).length_le_of_subset
    (show (b.root::vs) ⊆ B.S.faces.list from fun _ _ => B.S.faces.all _)
  rw [List.length_cons,B.S.faces.length] at a
  rw [p.length_eq,List.length_map]
  exact a

variable [DecidableEq V]

theorem Census.hit (c : Census B t o xs) (w : D → Meter Int) {col : V → Tint}
    {y : F} (ne : y ≠ B.out) (tri : Tricolor B.A B.face col y)
    (unique : ∀ z, z ≠ B.out → Tricolor B.A B.face col z → z = y) :
    Hits w (residual B.A (treeSum t (signal B.A col)) (signal B.A col)) y xs := by
  obtain ⟨b,node,vs,pair,root,star,l,_,p⟩ := c
  have ny : y ≠ b.root := by rwa [root]
  apply Hits.perm _ p.symm
  apply star.hits l w ny
  intro z nz
  have no : z ≠ B.out := by rwa [←root]
  rw [star.residual_sum B.S.darts B.S.toValid pair (signal_skew B.S.toValid col) nz,
    (B.inside z no).detect]
  exact ⟨unique z no,fun eq => eq ▸ tri⟩

end Diameter.Polygon
