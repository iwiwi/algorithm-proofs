module
public import Planar.SRoster

@[expose] public section

namespace Planar.SCPU
open Cell QPiece

namespace Pane
open scoped Classical
variable (b : Pane) (X Y : List b.p.V) (x y : b.p.V)
noncomputable def row (x : b.p.V) := sparse b.a.v (fun y => nat (b.cost x y)) Y
noncomputable def col (x : b.p.V) := sparse b.a.v (fun y => nat (b.cost y x)) Y
noncomputable def matrix := sparse b.a.v (b.row Y) X
noncomputable def fullTable := b.matrix b.a.marks b.a.marks
noncomputable def bundle (x : b.p.V) := pair (b.row (b.a.marks++X) x) (b.col (b.a.marks++X) x)
noncomputable def fringe := sparse b.a.v (b.bundle X) X

theorem entry (u : x ∈ X) (v : y ∈ Y) :
    Trie.get (Trie.get (b.matrix X Y) (b.a.v x)) (b.a.v y) = nat (b.cost x y) := by
  rw [matrix,sparse.entry b.a.inj u,row,sparse.entry b.a.inj v]

theorem get (u : b.p.active x) (v : b.p.active y) :
    Trie.get (Trie.get b.fullTable (b.a.v x)) (b.a.v y) = nat (b.cost x y) :=
  b.entry _ _ _ _ ((b.a.active _).mpr u) ((b.a.active _).mpr v)

theorem detects : (Trie.get (b.fringe X) (b.a.v x)).nilp = decide (x ∉ X) := by
  rw [fringe,sparse.read b.a.inj];split <;> simp_all [bundle]

theorem source (u : x ∈ X) (v : b.p.active y ∨ y ∈ X) :
    Trie.get (Trie.get (b.fringe X) (b.a.v x)).head (b.a.v y) = nat (b.cost x y) := by
  rw [fringe,sparse.entry b.a.inj u,bundle,hd,row,sparse.entry b.a.inj
    (List.mem_append.mpr (v.imp_left (b.a.active y).mpr))]

theorem target (u : b.p.active x ∨ x ∈ X) (v : y ∈ X) :
    Trie.get (Trie.get (b.fringe X) (b.a.v y)).tail (b.a.v x) = nat (b.cost x y) := by
  rw [fringe,sparse.entry b.a.inj v,bundle,tl,col,sparse.entry b.a.inj
    (List.mem_append.mpr (u.imp_left (b.a.active x).mpr))]

end Pane

namespace Ctx
open scoped Classical

variable {I : Type} {G : Ctx I} {b : I → Pane} {fee : I → Nat}
   {X : ∀ i, List (b i).p.V} {x y : ∀ i, (b i).p.V}

theorem Paid.get {C : I → Cell} {t j : I → Nat} (a : G.Paid C t) (h : G.Idx j) :
    G.Paid (fun i => Trie.get (C i) (j i)) t :=
  a.finish ((localVal ..).get (h.ext _))

theorem PriceSize.full (p : G.PriceSize b fee) (a : ∀ i, Bounded (b i).p (fee i) (b i).w)
    (f : G.Fast (fun i => (b i).fullTable))
    (u : ∀ i, (b i).p.active (x i)) (v : ∀ i, (b i).p.active (y i))
    (m : G.Idx (fun i => (b i).a.v (x i))) (n : G.Idx (fun i => (b i).a.v (y i))) :
    G.Idx (fun i => (b i).cost (x i) (y i)) :=
  ⟨((f.get m).get n).same (fun i => (b i).get _ _ (u i) (v i)),p.point a x y⟩

theorem Window.fringeEntry (z : G.Window b)
    (f : G.Fast (fun i => (b i).fringe (X i)))
    (u : ∀ i, (b i).p.active (x i) ∨ x i ∈ X i)
    (v : ∀ i, (b i).p.active (y i) ∨ y i ∈ X i)
    (m : G.Idx (fun i => (b i).a.v (x i))) (n : G.Idx (fun i => (b i).a.v (y i))) :
    G.Fast (fun i => nat ((b i).cost (x i) (y i))) := by
  have a : G.Test (fun i => decide (x i ∉ X i)) :=
    (f.get m).empty.same (fun i => (b i).detects ..)
  have q : G.Test (fun i => decide (y i ∉ X i)) :=
    (f.get n).empty.same (fun i => (b i).detects ..)
  apply sides a
  · apply sides (q.pull (Access.use G Subtype.val))
    · let D := {i : {i // decide (x i ∉ X i) = true} // decide (y i.val ∉ X i.val) = true}
      let r := fun i : D => i.val.val
      exact (z.price (x:=fun i => x (r i)) (y:=fun i => y (r i)) (Access.use G r)
        (fun i => (u _).resolve_right (of_decide_eq_true i.val.property))
        (fun i => (v _).resolve_right (of_decide_eq_true i.property)) (m.use r) (n.use r)).1
    · apply Fast.same ((((f.get n).right.get m).use Subtype.val).use Subtype.val)
      intro i
      exact (b _).target _ _ _ (u _) (Classical.byContradiction (of_decide_eq_false i.property))
  · apply Fast.same (((f.get m).left.get n).use Subtype.val)
    intro i
    exact (b _).source _ _ _ (Classical.byContradiction (of_decide_eq_false i.property)) (v _)

theorem Window.openWith (z : G.Window b) (p : G.PriceSize b fee)
    (a : ∀ i, Bounded (b i).p (fee i) (b i).w) (f : G.Fast (fun i => (b i).fringe (X i)))
    (l : G.Roster (A:=fun i => (b i).p.V) (fun i => (b i).a.v) X)
    (u : G.Small (fun i => (X i).length)) : G.Opened b X := by
  refine ⟨z,l.list,u,?_⟩
  intro J H r x y h q v m n
  exact ⟨(z.pull h).fringeEntry (x:=x) (y:=y) (X:=fun i => X (r i))
    (f.pull h) q v m n,(p.pull h).point (fun _ => a _) x y⟩

end Ctx
end Planar.SCPU
