module
public import Planar.SCombine

@[expose] public section

namespace Planar.SCPU
open QPiece Cell

namespace Ctx
variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I}
    {p : I → Piece} {a : ∀ i, Atlas (p i)}
    {j k : ∀ i, (p i).F} {L : ∀ i, List (p i).V}

structure Survey (G : Ctx I) {p : I → Piece} (a : ∀ i, Atlas (p i)) : Prop where
  name : G.Codes (A:=fun i => (p i).V) (fun i => (a i).v)
  face : G.Codes (A:=fun i => (p i).F) (fun i => (a i).f)
  h : G.Idx (fun i => (p i).h)
  small : G.Small (fun i => (a i).holes.length)
  holes : G.Fast (fun i => seq (fun j => nat ((a i).f j)) (a i).holes)
  locate : ∀ ⦃J : Type⦄ ⦃H : Ctx J⦄ ⦃f : J → I⦄ ⦃x : ∀ l, (p (f l)).V⦄,
    Access G H f → (∀ l, (p (f l)).active (x l)) → H.Idx (fun l => (a (f l)).v (x l)) →
    H.Idx (fun l => (a (f l)).f ((a (f l)).atFace (x l))) ∧
      H.Idx (fun l => (a (f l)).pos (x l))
  rim : ∀ ⦃J : Type⦄ ⦃H : Ctx J⦄ ⦃f : J → I⦄ ⦃j : ∀ l, (p (f l)).F⦄,
    Access G H f → (∀ l, j l ∈ (a (f l)).holes) → H.Idx (fun l => (a (f l)).f (j l)) →
      H.Idx (fun l => (p (f l)).rim (j l))
  point : ∀ ⦃J : Type⦄ ⦃H : Ctx J⦄ ⦃f : J → I⦄ ⦃j : ∀ l, (p (f l)).F⦄ ⦃u : J → Nat⦄,
    Access G H f → (∀ l, j l ∈ (a (f l)).holes) → H.Idx (fun l => (a (f l)).f (j l)) →
      H.Idx u → (∀ l, u l < (p (f l)).rim (j l)) →
      H.Idx (fun l => (a (f l)).v (((a (f l)).line (j l)).point (u l)))
  turns : ∀ ⦃J : Type⦄ ⦃H : Ctx J⦄ ⦃f : J → I⦄
    ⦃j k : ∀ l, (p (f l)).F⦄ ⦃u v : J → Nat⦄,
    Access G H f → (∀ l, j l ∈ (a (f l)).holes) → H.Idx (fun l => (a (f l)).f (j l)) →
      (∀ l, k l ∈ (a (f l)).holes) → H.Idx (fun l => (a (f l)).f (k l)) →
      H.Idx u → H.Idx v → (∀ l, u l < (p (f l)).rim (j l)) →
      (∀ l, v l < (p (f l)).rim (k l)) →
      H.Num (fun l => ((a (f l)).path (j l) (k l)).turn ((a (f l)).line (j l)) (u l)) ∧
      H.Num (fun l => ((a (f l)).path (j l) (k l)).turn ((a (f l)).line (k l)) (v l))

theorem Survey.pull (z : G.Survey a) (q : Access G H f) :
    H.Survey (p:=fun l => p (f l)) (fun l => a (f l)) :=
  ⟨z.name.pull q,z.face.pull q,z.h.pull q,z.small.pull q,z.holes.pull q,
   fun ⦃_ _ _ _⦄ h => z.locate (q.comp h), fun ⦃_ _ _ _⦄ h => z.rim (q.comp h),
   fun ⦃_ _ _ _ _⦄ h => z.point (q.comp h), fun ⦃_ _ _ _ _ _ _⦄ h => z.turns (q.comp h)⟩

theorem Survey.offsets (z : G.Survey a)
    (l : G.Fast (fun i => seq (fun x => nat ((a i).v x)) (L i)))
    (h : ∀ i x, x ∈ L i → (p i).active x) (m : G.Idx (fun i => (a i).f (j i))) :
    G.Paid (fun i => seq nat ((a i).offsets (L i) (j i))) (fun i => (L i).length) := by
  let V := fun i => (p i).V
  let C := fun i x => nat ((a i).v x)
  let K := G.atItem (A:=V) L C
  have u := G.item_access (A:=V) L C
  have x := z.locate (x:=fun l : Item (A:=V) L => l.x) u (fun l => h _ _ l.mem)
    ⟨K.here.right,(z.name.pull u).count (fun l : Item (A:=V) L => l.x)⟩
  apply (keepList (A:=V) (L:=L) (code:=C) l (fun i => (a i).on (j i))
    (x.1.eq (m.pull u))).bind
  let R := fun i => (a i).part (L i) (j i)
  let D := G.extend (fun i => seq (C i) (R i))
  let U := D.atItem (A:=V) R C
  have t : Access G U Item.i := ⟨fun _ => rfl,U.here.left.left⟩
  have y := z.locate (x:=fun l : Item (A:=V) R => l.x) t (fun v => h _ _ (List.mem_filter.mp v.mem).1)
    ⟨U.here.right,(z.name.pull t).count (fun l : Item (A:=V) R => l.x)⟩
  apply Paid.same ((mapLinear (G:=D) (A:=V) (L:=R) (code:=C) D.here.right
    (fun i x => nat ((a i).pos x)) y.2.1).le (fun _ => List.length_filter_le _ _))
  intro i;rw [Atlas.offsets,seq_map]

theorem Survey.points (z : G.Survey a) (h : ∀ i x, x ∈ L i → (p i).active x)
    (s : ∀ i, j i ∈ (a i).holes) (m : G.Idx (fun i => (a i).f (j i))) :
    G.Points (A:=fun i => (p i).V) (fun i => (a i).v)
      (fun i => ((a i).line (j i)).point) (fun i => (a i).offsets (L i) (j i)) := by
  intro J H f u w k y
  have r := z.rim (j:=fun l => j (f l)) w (fun _ => s _) (m.pull w)
  have q : ∀ l, u l < (p (f l)).rim (j (f l)) :=
    fun l => (a _).valid _ (h _) _ (k l)
  exact z.point w (fun _ => s _) (m.pull w) ⟨y,r.2.mono (fun l => Nat.le_of_lt (q l))⟩ q

end Ctx
end Planar.SCPU
