module

public import Diameter.PathIndex

@[expose] public section

/-!
# Combined primal and complementary indices

The input streams contain intervals of parent and face-incidence
records, not a full copy of every version. All version selections
for a single diagram use the same two books.
-/

namespace Diameter.Polygon
open TimeLine Cluster Climb Planar.QCircuit

variable {V D F : Type} {B : Disk V D F} {P : Ports D}
  {K : V → Nat} {n h l r k bits fee : Nat} {o : Nat → D}
  {edgesAt : List (Span (Link V))} {starsAt : List (Span (Row D F))}
  {pick : Nat → Meter Nat}

def primalAt (K : V → Nat) (paths : Climb.Atlas V) (pick : Nat → Meter Nat) : Primal V :=
  fun a =>
    let i := pick a
    let tables := paths.get i.out
    ⟨(i.out,query K tables.out), i.work+tables.work+1⟩

structure Streams (B : Disk V D F) (o : Nat → D)
    (edgesAt : List (Span (Link V))) (starsAt : List (Span (Row D F)))
    (pick : Nat → Meter Nat) (n l r : Nat) : Prop where
  bound : B.f ≤ 2^n
  all : ∀ i, l ≤ i → i < r → ∃ t, Census B t (o i) (now i starsAt)
  version : ∀ a, a < B.m →
    let i := (pick a).out
    l ≤ i ∧ i < r ∧ ∃ t, Rooted B a t ∧ (∀ x, t.depth x+1 < 2^n) ∧
    Complete t (now i edgesAt) ∧ Census B t (o i) (now i starsAt)

theorem Streams.across (S : Streams B o edgesAt starsAt pick n l r)
    (rev : P.rev = B.A.rev) : Across P o n l r [] starsAt := by
  intro i lo hi
  obtain ⟨t,c⟩ := S.all i lo hi
  obtain ⟨v,_,s⟩ := c.valid rev
  exact ⟨v,Nat.lt_of_lt_of_le s S.bound⟩

def pathCost (h k n : Nat) := 3+(h+1)*(k+3)+(h+1)*(n+2)

theorem Streams.access (S : Streams B o edgesAt starsAt pick n l r)
    (keys : Keys K k) (height : r-l ≤ 2^h) (limit : pathCost h k n ≤ 6*fee+8)
    (serve : ∀ i, i < B.m → (pick i).work+h+2 ≤ fee) :
    Access B o starsAt (primalAt K (assemble K n h l r [] edgesAt).out pick) l r n fee := by
  constructor
  intro a ha
  obtain ⟨lo,hi,t,root,cap,complete,census⟩ := S.version a ha
  obtain ⟨cost,len,rows,all,closed⟩ := assemble_spec keys lo hi height (Closed.nil K t)
    (jobs:=edgesAt) complete (n:=n) (by intro x; have := cap x; omega)
  rw [List.length_nil,Nat.zero_add] at len
  rw [Nat.zero_add] at closed
  have price := serve a ha
  have idx := query_spec keys closed all.2 cap len
  refine ⟨lo,hi,by simp only [primalAt]; omega,t,root,?_,census⟩
  exact ⟨cap,fun x => ⟨(idx.level x).1,Nat.le_trans (idx.level x).2 limit⟩,
    fun x i b => ⟨(idx.find x i b).1,(idx.find x i b).2.1,Nat.le_trans (idx.find x i b).2.2 limit⟩⟩

def buildCost (h len jobs : Nat) := jobs+12*len+h*(36*jobs)

theorem primal_cost (keys : Keys K k) (lt : l < r) (n h : Nat) (jobs : List (Span (Link V))) :
    (assemble K n h l r [] jobs).work ≤
    buildCost h (r-l) jobs.length * (perLayer n k h+6) := by
  apply Nat.le_trans (assemble_cost (j:=h) keys lt (by simp) n jobs)
  apply Nat.mul_le_mul_right
  have := Nat.mul_le_mul_left h
    (show 18*TimeLine.changes l r jobs ≤ 36*jobs.length by have := changes_bound l r jobs; omega)
  unfold buildCost units
  omega

variable [DecidableEq D] [DecidableEq V]

theorem indexed_diagram (S : Streams B o edgesAt starsAt pick n l r)
    (keys : Keys K k) (proper : Proper P bits) (rev : P.rev = B.A.rev)
    (height : r-l ≤ 2^h) (limit : pathCost h k n ≤ 6*fee+8)
    (serve : ∀ i, i < B.m → (pick i).work+h+2 ≤ fee)
    {w : Scores V} {ends : Ends D V} {corners : Corners F V}
    (data : B.Available w fee) (near : EndData B ends fee) (pts : B.CornerData corners fee) :
    let a := primalAt K (assemble K n h l r [] edgesAt).out pick
    let b := (prepare P n h l r [] starsAt).out
    let z := diagram B.m a b w ends corners B.out
    (∀ i j, (i,j) ∈ z.out ↔ B.links (Disk.all B.m) i j) ∧
    z.out.length ≤ 2*B.m ∧ z.work ≤ diagramCost B.m n h n fee :=
  diagram_spec proper rev (S.across rev) height (S.access keys height limit serve) data near pts

end Diameter.Polygon
