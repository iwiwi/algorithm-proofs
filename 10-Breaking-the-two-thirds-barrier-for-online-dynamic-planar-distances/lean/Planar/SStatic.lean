module
public import Planar.SOrientation

@[expose] public section

namespace Planar.SCPU
open QCircuit QCircuit.Layout QPiece Cell

namespace Atlas
variable {p : Piece} (a : Atlas p)

noncomputable def coords (x : p.V) := pair (nat (a.f (a.atFace x))) (nat (a.pos x))

noncomputable def pathData (j k : p.F) :=
  pair (Trie.array (p.rim j) (fun u => atom ((a.path j k).turn (a.line j) u)))
       (Trie.array (p.rim k) (fun u => atom ((a.path j k).turn (a.line k) u)))

noncomputable def faceData (j : p.F) :=
  pair (nat (p.rim j)) (pair (Trie.array (p.rim j) (fun u => nat (a.v ((a.line j).point u))))
    (sparse a.f (a.pathData j) a.holes))

noncomputable def info :=
  pair (nat p.h) (pair (seq (fun j => nat (a.f j)) a.holes)
    (pair (seq (fun x => nat (a.v x)) a.marks)
      (pair (sparse a.v a.coords a.marks) (sparse a.f a.faceData a.holes))))

end Atlas

namespace Ctx
variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I}
    {p : I → Piece} {a : ∀ i, Atlas (p i)} {b : I → Board} {W : Nat}
    {j k : ∀ i, (b i).p.F}

theorem Ribbon.survey (z : G.Ribbon b) :
    G.Survey (p:=fun i => (b i).p) (fun i => (b i).atlas) := by
  refine ⟨z.net.v.codes,z.net.f.codes,z.h,?_,z.holeList.list,?_,?_,?_,?_⟩
  · exact z.net.f.few.le (fun i => List.length_filter_le ..)
  · intro J H f x h _ m
    exact (z.pull h).locate m
  · intro J H f j h _ m
    exact (z.pull h).rim m
  · intro J H f j u h _ m n k
    exact (z.pull h).point m n k
  · intro J H f j k u v h _ m _ n r s x y
    exact ⟨(z.pull h).turn m n m r x,(z.pull h).turn m n n s y⟩

theorem Ribbon.pathData (z : G.Ribbon b)
    (r : G.Idx (fun i => (b i).f.key (j i))) (s : G.Idx (fun i => (b i).f.key (k i))) :
    G.Fast (fun i => (b i).atlas.pathData (j i) (k i)) := by
  have one (y : ∀ i, (b i).p.F) (m : G.Idx (fun i => (b i).f.key (y i))) :
      G.Fast (fun i => Trie.array ((b i).p.rim (y i))
        (fun u => atom (((b i).path (j i) (k i)).turn ((b i).line (y i)) u))) := by
    let n i := (b i).p.rim (y i)
    have h := atPlace_access G n
    apply Paid.quick ((z.rim m).array ?_) (z.few_rim y)
    exact ((z.pull h).turn (r.pull h) (s.pull h) (m.pull h)
      (atPlace_idx (z.rim m).2) (fun u => u.below)).1
  exact (one j r).pair (one k s)

theorem Ribbon.faceData (z : G.Ribbon b) (r : G.Idx (fun i => (b i).f.key (j i))) :
    G.Fast (fun i => (b i).atlas.faceData (j i)) := by
  have m := z.rim r
  have y := z.holeList
  have k := y.access
  refine m.1.pair (Fast.pair (Paid.quick (m.array ?_) (z.few_rim j))
    ((y.tabulate (fun i => (b i).atlas.pathData (j i)) ?_).quick z.survey.small))
  · have h := atPlace_access G (fun i => (b i).p.rim (j i))
    exact ((z.pull h).point (r.pull h) (atPlace_idx m.2) (fun u => u.below)).1
  · exact (z.pull k).pathData (r.pull k) y.code

theorem Ribbon.info (z : G.Ribbon b) : G.Fast (fun i => (b i).atlas.info) := by
  have x := z.markList
  have y := z.holeList
  have m := (z.pull x.access).locate x.code
  have low : G.Small (fun i => (b i).atlas.marks.length) :=
    z.net.v.few.le (fun _ => List.length_filter_le ..)
  have v := (x.tabulate (fun i => (b i).atlas.coords) (m.1.1.pair m.2.1)).quick low
  have w := (y.tabulate (fun i => (b i).atlas.faceData)
    ((z.pull y.access).faceData y.code)).quick z.survey.small
  exact z.h.1.pair (y.list.pair (x.list.pair (v.pair w)))

structure Style (G : Ctx I) {p : I → Piece} (a : ∀ i, Atlas (p i)) : Prop where
  name : G.Codes (fun i => (a i).v)
  face : G.Codes (fun i => (a i).f)
  h : G.Count (fun i => (p i).h)
  small : G.Small (fun i => (a i).holes.length)

theorem Style.pull (u : G.Style a) (h : Access G H f) :
    H.Style (p:=fun j => p (f j)) (fun j => a (f j)) :=
  ⟨u.name.pull h,u.face.pull h,u.h.pull h,u.small.pull h⟩

theorem Style.faceData (_ : G.Style a) (h : G.Fast (fun i => (a i).info))
    {j : ∀ i, (p i).F} (q : ∀ i, j i ∈ (a i).holes) (r : G.Idx (fun i => (a i).f (j i))) :
    G.Fast (fun i => (a i).faceData (j i)) :=
  Fast.entry (A:=fun i => (p i).F) (e:=fun i => (a i).f)
    (L:=fun i => (a i).holes) (f:=fun i => (a i).faceData)
    h.right.right.right.right (fun i => (a i).face) q r

end Ctx
end Planar.SCPU

namespace Planar.SCPU.Ctx
open QPiece QCircuit Cell
variable {I : Type} {G : Ctx I} {p : I → Piece} {a : ∀ i, Atlas (p i)}

theorem Style.survey (s : G.Style a) (h : G.Fast (fun i => (a i).info)) : G.Survey a := by
  refine ⟨s.name,s.face,⟨h.left,s.h⟩,s.small,h.right.left,?_,?_,?_,?_⟩
  · intro J H f x t u k
    have c := Fast.entry (A:=fun j => (p (f j)).V) (e:=fun j => (a (f j)).v)
      (L:=fun j => (a (f j)).marks) (f:=fun j => (a (f j)).coords) (x:=x)
      (h.right.right.right.left.pull t) (fun j => (a (f j)).inj)
      (fun j => ((a (f j)).active _).mpr (u j)) k
    refine ⟨⟨c.left,(s.face.pull t).count _⟩,c.right,(s.h.pull t).mono ?_⟩
    intro j
    have b := ((a (f j)).place _ (u j)).2.1
    exact Nat.le_trans (Nat.le_of_lt b) ((p (f j)).G.darts.bound _)
  · intro J H f j t u k
    exact ⟨((s.pull t).faceData (h.pull t) u k).left,
      (s.h.pull t).mono (fun l => (p (f l)).G.darts.bound _)⟩
  · intro J H f j v t u k m n
    have e := (s.pull t).faceData (h.pull t) u k
    exact ⟨Fast.read (f:=fun l z => nat ((a (f l)).v (((a (f l)).line (j l)).point z)))
      e.right.left m n,(s.name.pull t).count _⟩
  · intro J H f j k u v t q r w z m n l g
    have e := (s.pull t).faceData (h.pull t) q r
    have c := Fast.entry (A:=fun j => (p (f j)).F) (e:=fun j => (a (f j)).f)
      (L:=fun j => (a (f j)).holes) (f:=fun i => (a (f i)).pathData (j i))
      (x:=k) e.right.right (fun j => (a (f j)).face) w z
    let y i := (a (f i)).path (j i) (k i)
    exact ⟨⟨Fast.read (f:=fun i z => atom ((y i).turn ((a (f i)).line (j i)) z)) c.left m l,
      Count.abs ((s.h.pull t).mono (fun i => turn_bound (p:=p (f i)) _ _ _))⟩,
      ⟨Fast.read (f:=fun i z => atom ((y i).turn ((a (f i)).line (k i)) z)) c.right n g,
      Count.abs ((s.h.pull t).mono (fun i => turn_bound (p:=p (f i)) _ _ _))⟩⟩

end Planar.SCPU.Ctx
