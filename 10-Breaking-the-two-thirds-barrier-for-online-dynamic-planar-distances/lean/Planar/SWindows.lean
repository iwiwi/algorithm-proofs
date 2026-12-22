module
public import Planar.SSurvey

@[expose] public section

namespace Planar.SCPU.Ctx
open QPiece Cell
variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I}
    {b : I → Pane} {j k : ∀ i, (b i).p.F} {L : ∀ i, List (b i).p.V} {u v : I → Nat}

structure Window (G : Ctx I) (b : I → Pane) : Prop where
  survey : G.Survey (p:=fun i => (b i).p) (fun i => (b i).a)
  pad : G.Idx (fun i => (b i).pad)
  price : ∀ ⦃J : Type⦄ ⦃H : Ctx J⦄ ⦃f : J → I⦄ ⦃x y : ∀ l, (b (f l)).p.V⦄,
    Access G H f → (∀ l, (b (f l)).p.active (x l)) → (∀ l, (b (f l)).p.active (y l)) →
    H.Idx (fun l => (b (f l)).a.v (x l)) → H.Idx (fun l => (b (f l)).a.v (y l)) →
    H.Idx (fun l => (b (f l)).cost (x l) (y l))
  copy : ∀ ⦃J : Type⦄ ⦃H : Ctx J⦄ ⦃f : J → I⦄ ⦃j k : ∀ l, (b (f l)).p.F⦄
    ⦃x y : ∀ l, (b (f l)).p.V⦄,
    Access G H f → (∀ l, j l ∈ (b (f l)).a.holes) → H.Idx (fun l => (b (f l)).a.f (j l)) →
      (∀ l, k l ∈ (b (f l)).a.holes) → H.Idx (fun l => (b (f l)).a.f (k l)) →
      (∀ l, j l ≠ k l) → (∀ l, (b (f l)).p.active (x l)) → (∀ l, (b (f l)).p.active (y l)) →
      H.Idx (fun l => (b (f l)).a.v (x l)) → H.Idx (fun l => (b (f l)).a.v (y l)) →
      H.Idx (fun l => (b (f l)).raised (j l) (k l) (x l) (y l))

theorem Window.pull (z : G.Window b) (a : Access G H f) :
    H.Window (fun l => b (f l)) :=
  ⟨z.survey.pull a,z.pad.pull a,fun ⦃_ _ _ _ _⦄ h => z.price (a.comp h),
    fun ⦃_ _ _ _ _ _ _⦄ h => z.copy (a.comp h)⟩

theorem Window.angle (z : G.Window b)
    (s : ∀ i, j i ∈ (b i).a.holes) (m : G.Idx (fun i => (b i).a.f (j i)))
    (t : ∀ i, k i ∈ (b i).a.holes) (n : G.Idx (fun i => (b i).a.f (k i)))
    (d : ∀ i, j i ≠ k i) (g : G.Idx u) (q : G.Idx v)
    (r : ∀ i, u i < (b i).p.rim (j i)) (a : ∀ i, v i < (b i).p.rim (k i)) :
    G.Num (fun i => (b i).peak (j i) (k i) (u i) (v i)) := by
  have h := Access.refl G
  have x := z.survey.point (j:=j) h s m g r
  have y := z.survey.point (j:=k) h t n q a
  have l := z.survey.turns (j:=j) (k:=k) h s m t n g q r a
  let X := fun i => ((b i).a.line (j i)).point (u i)
  let Y := fun i => ((b i).a.line (k i)).point (v i)
  have e : ∀ i, (b i).p.active (X i) := fun i => (b i).a.marked _ (s i) (r i)
  have w : ∀ i, (b i).p.active (Y i) := fun i => (b i).a.marked _ (t i) (a i)
  have o := z.price (x:=X) (y:=Y) h e w x y
  have p := z.copy (j:=j) (k:=k) (x:=X) (y:=Y) h s m t n d e w x y
  have radix := (z.pad.mul (((Idx.const _ 2).mul z.survey.h).increment)).increment
  have digit := (p.int.sub (radix.int.mul o.int)).div z.pad.int
  exact ((Num.const _ 2).mul ((digit.sub l.1).add l.2)).same (fun i => (b i).read ..)

theorem Window.bands (z : G.Window b)
    (s : ∀ i, j i ∈ (b i).a.holes) (m : G.Idx (fun i => (b i).a.f (j i)))
    (t : ∀ i, k i ∈ (b i).a.holes) (n : G.Idx (fun i => (b i).a.f (k i)))
    (d : ∀ i, j i ≠ k i) (h : ∀ i x, x ∈ L i → (b i).p.active x) :
    G.BandsAt (fun i => (b i).levels (j i) (k i)) (fun i => (b i).a.offsets (L i) (j i))
      (fun i => (b i).a.offsets (L i) (k i)) := by
  refine ⟨fun i => (b i).data _ _ (h i) (d i),
    z.angle s m t n d (Idx.const _ 0) (Idx.const _ 0)
      (fun _ => Piece.rim_pos ..) (fun _ => Piece.rim_pos ..),?_⟩
  intro J H f x y w r a l v
  exact (z.pull w).angle (j:=fun i => j (f i)) (k:=fun i => k (f i))
    (fun _ => s _) (m.pull w) (fun _ => t _) (n.pull w) (fun _ => d _) r a
    (fun i => (b _).a.valid _ (h _) _ (l i)) (fun i => (b _).a.valid _ (h _) _ (v i))

end Planar.SCPU.Ctx
