module
public import Planar.SUnpack

@[expose] public section

namespace Planar.SCPU.Ctx
open Cell QPiece
variable {I J : Type} {G : Ctx I} {H : Ctx J} {r : J → I}
  {b : I → Pane} {X : ∀ i, List (b i).p.V} {x y : ∀ i, (b i).p.V}
  {fee t : I → Nat}

abbrev Vertices (G : Ctx I) (b : I → Pane) (X : ∀ i, List (b i).p.V) :=
  G.Roster (A:=fun i => (b i).p.V) (fun i => (b i).a.v) X
abbrev Marked (G : Ctx I) (b : I → Pane) :=
  G.Vertices b (fun i => (b i).a.marks)
abbrev Len (G : Ctx I) (b : I → Pane) (t : I → Nat) :=
  G.Bound (fun i => (b i).a.marks.length) t

structure EndPrices (G : Ctx I) (b : I → Pane) (X : ∀ i, List (b i).p.V) : Prop where
  row : ∀ ⦃J : Type⦄ ⦃H : Ctx J⦄ ⦃r : J → I⦄ ⦃x y : ∀ l, (b (r l)).p.V⦄, Access G H r →
    (∀ l, x l ∈ X (r l)) → (∀ l, (b (r l)).p.active (y l) ∨ y l ∈ X (r l)) →
    H.Idx (fun l => (b (r l)).a.v (x l)) → H.Idx (fun l => (b (r l)).a.v (y l)) →
    H.Idx (fun l => (b (r l)).cost (x l) (y l))
  col : ∀ ⦃J : Type⦄ ⦃H : Ctx J⦄ ⦃r : J → I⦄ ⦃x y : ∀ l, (b (r l)).p.V⦄, Access G H r →
    (∀ l, x l ∈ X (r l)) → (∀ l, (b (r l)).p.active (y l) ∨ y l ∈ X (r l)) →
    H.Idx (fun l => (b (r l)).a.v (x l)) → H.Idx (fun l => (b (r l)).a.v (y l)) →
    H.Idx (fun l => (b (r l)).cost (y l) (x l))

theorem EndPrices.pull (p : G.EndPrices b X) (a : Access G H r) :
    H.EndPrices (fun i => b (r i)) (fun i => X (r i)) :=
  ⟨fun ⦃_ _ _ _ _⦄ h => p.row (a.comp h),fun ⦃_ _ _ _ _⦄ h => p.col (a.comp h)⟩

theorem EndPrices.bundle (p : G.EndPrices b X)
    (v : G.Vertices b (fun i => (b i).a.marks ++ X i))
    (u : ∀ i, x i ∈ X i) (k : G.Idx (fun i => (b i).a.v (x i))) :
    G.Paid (fun i => (b i).bundle (X i) (x i))
      (fun i => ((b i).a.marks ++ X i).length) := by
  let Y := fun i => (b i).a.marks ++ X i
  let U := Item (A:=fun i => (b i).p.V) Y
  have a (l : U) : x l.i ∈ X l.i := u _
  have h (l : U) : (b l.i).p.active l.x ∨ l.x ∈ X l.i :=
    (List.mem_append.mp l.mem).imp_left ((b _).a.active _).mp
  have z := p.row (x:=fun l : U => x l.i) (y:=fun l : U => l.x) v.access a h
    (k.pull v.access) v.code
  have w := p.col (x:=fun l : U => x l.i) (y:=fun l : U => l.x) v.access a h
    (k.pull v.access) v.code
  exact (v.tabulate (fun i y => nat ((b i).cost (x i) y)) z.1).pair
    (v.tabulate (fun i y => nat ((b i).cost y (x i))) w.1)

theorem EndPrices.build (p : G.EndPrices b X) (m : G.Marked b) (s : G.Len b t)
    (v : G.Vertices b X) (l : G.Small (fun i => (X i).length)) :
    G.Paid (fun i => (b i).fringe (X i)) t := by
  let Y := fun i => (b i).a.marks ++ X i
  let K := G.extend (fun i => seq (fun x => nat ((b i).a.v x)) (Y i))
  have r : Access G K id := (Access.refl G).ext
  have a := v.pull r
  have u : K.Vertices b Y := ⟨v.name,K.here.right⟩
  have c : G.Bound (fun i => (Y i).length) t :=
    (s.add (Bound.constant l)).shrink (by simp [Y])
  apply ((m.join v).weaken s).bind
  apply a.few (t:=t) (fun i => (b i).bundle (X i)) _ l
  let U := Item (A:=fun i => (b i).p.V) X
  exact ((p.pull (r.comp a.access)).bundle (x:=fun i : U => i.x) (u.pull a.access)
    (fun i => i.mem) a.code).weaken (c.pull (r.comp a.access))

theorem unpackEnds (pad : G.Idx (fun i => (b i).pad)) (u : G.Idx (fun i => (b i).p.h))
    (W : Nat) (f : G.Fast (fun i => ((b i).packed W).fringe (X i)))
    (p : G.PriceSize (fun i => (b i).packed W) fee)
    (h : ∀ i, Bounded (b i).p (fee i) (b i).w) : G.EndPrices b X := by
  constructor
  · intro J H r x y a l v m n
    apply unpack (b:=fun j => b (r j)) (x:=x) (y:=y) (pad.pull a) (u.pull a) W
    exact ⟨(((f.pull a).get m).left.get n).same (fun i =>
      ((b _).packed W).source _ _ _ (l i) (v i)),(p.pull a).point (fun _ => h _) x y⟩
  · intro J H r x y a l v m n
    apply unpack (b:=fun j => b (r j)) (x:=y) (y:=x) (pad.pull a) (u.pull a) W
    exact ⟨(((f.pull a).get m).right.get n).same (fun i =>
      ((b _).packed W).target _ _ _ (v i) (l i)),(p.pull a).point (fun _ => h _) y x⟩

theorem recoverEnds (pad : G.Idx (fun i => (b i).pad)) (u : G.Idx (fun i => (b i).p.h))
    (W : Nat) (f : G.Expose (fun i => (b i).packed W) t)
    (p : G.PriceSize (fun i => (b i).packed W) fee)
    (h : ∀ i, Bounded (b i).p (fee i) (b i).w)
    (m : G.Marked b) (s : G.Len b t) :
    G.Expose b t := by
  intro J H r X a v l
  apply (f (X:=X) a v l).bind
  let K := H.extend (fun i => ((b (r i)).packed W).fringe (X i))
  have q : Access H K id := (Access.refl H).ext
  have z := a.comp q
  exact (unpackEnds (b:=fun j => b (r j)) (X:=X) (pad.pull z) (u.pull z) W
    K.here.right (p.pull z) (fun _ => h _)).build (m.pull z) (s.pull z) (v.pull q) l

end Planar.SCPU.Ctx
