module

public import Diameter.SignedQuery

@[expose] public section

/-!
# Costed construction of the exact neighbor graph for one query

A single prepared sequence of complementary trees can be shared by
many source queries. A query selects the version to use separately
for each apex that occurs first in a triple.
-/

namespace Diameter.Polygon

open Cluster TimeLine Planar.QCircuit

variable {V D F : Type}

/-- Pointer to a version together with the primal level-ancestor index. -/
abbrev Primal (V : Type) := Nat → Meter (Nat × Ancestors V)

def triangle (primal : Primal V) (book : Atlas D F)
    (w : Scores V) (ends : Ends D V) (out : F) : TriangleQuery F :=
  fun a b c =>
    (primal a).next (fun version =>
      locate book version.1 out (signed version.2 (tint w a b c) ends))

def diagram (m : Nat) (primal : Primal V) (book : Atlas D F)
    (w : Scores V) (ends : Ends D V) (corners : Corners F V) (out : F) :=
  edges (diagonal w corners (triangle primal book w ends out)) m

def rate (n h k fee : Nat) := fee+1+locateCost n h (signedCost k fee)

def diagramCost (m n h k fee : Nat) :=
  m*(depth (m-1)*(6*(rate n h k fee+25*fee+29)+12)+1)+2*m+depth (m-1)+1

variable {B : Disk V D F} {primal : Primal V} {P : Ports D}
    {o : Nat → D} {n h k l r width fee : Nat}
    {jobs : List (Span (Row D F))} {w : Scores V}
    {corners : Corners F V} {ends : Ends D V}

structure Access (B : Disk V D F) (o : Nat → D) (jobs : List (Span (Row D F)))
    (primal : Primal V) (l r k fee : Nat) : Prop where
  version : ∀ a, a < B.m →
    let z := primal a
    l ≤ z.out.1 ∧ z.out.1 < r ∧ z.work ≤ fee ∧
    ∃ t, Rooted B a t ∧ Indexed t z.out.2 k (6*fee+8) ∧
      Census B t (o z.out.1) (now z.out.1 jobs)

variable [DecidableEq D] [DecidableEq V]

theorem triangle_spec (proper : Proper P width) (rev : P.rev = B.A.rev)
    (across : Across P o n l r [] jobs) (small : r-l ≤ 2^h)
    (access : Access B o jobs primal l r k fee) (data : B.Available w fee)
    (near : EndData B ends fee) :
    B.Locates (triangle primal (prepare P n h l r [] jobs).out w ends B.out) (rate n h k fee) := by
  intro a b c ab bc cm
  obtain ⟨lo,hi,work,t,root,index,census⟩ := access.version a (by omega)
  have rim := B.rim ab bc cm
  obtain ⟨u,ne,tri,only⟩ := rim.unique_tri B.S B.inside (B.connected ab bc cm)
  have read := signed_spec near data root index ab bc cm
  have short := (census.valid rev).2.1
  have target := census.hit (signed (primal a).out.2 (tint w a b c) ends) ne tri only
  have skew : Balanced P
      (residual B.A (treeSum t (signal B.A (B.paint (three a b c) a b)))
        (signal B.A (B.paint (three a b c) a b))) := by
    unfold Balanced
    rw [rev]
    exact residual_skew B.S.toValid _ (signal_skew B.S.toValid _)
  obtain ⟨eq,cost⟩ := locate_spec proper lo hi across small read skew short target B.out
  simp only [triangle,Meter.next_out,Meter.next_work,eq,rate]
  exact ⟨ne,(B.tri_iff ab bc cm _ ne).mp tri,by omega⟩

theorem diagram_spec (proper : Proper P width) (rev : P.rev = B.A.rev)
    (across : Across P o n l r [] jobs) (small : r-l ≤ 2^h)
    (access : Access B o jobs primal l r k fee) (data : B.Available w fee)
    (near : EndData B ends fee) (pts : B.CornerData corners fee) :
    let z := diagram B.m primal (prepare P n h l r [] jobs).out w ends corners B.out
    (∀ i j, (i,j) ∈ z.out ↔ B.links (Disk.all B.m) i j) ∧
    z.out.length ≤ 2*B.m ∧ z.work ≤ diagramCost B.m n h k fee :=
  Disk.graph data pts (triangle_spec proper rev across small access data near)

end Diameter.Polygon
