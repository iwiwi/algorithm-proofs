module
public import Planar.SWindows

@[expose] public section

namespace Planar.SCPU.Pane
open QPiece QBox

variable (b : Pane) (L : List b.p.V) (j k : b.p.F)
theorem span (h : ∀ x ∈ L, b.p.active x) :
    Rect.volume (b.cross L j k) ≤ 12*(b.p.h.log2+2)*L.length := by
  unfold cross;split
  · apply Nat.le_trans (Rect.carve_grid ..)
    apply Nat.le_trans (halves_weight ..)
    have v := QFast.log_mono (show b.p.rim j ≤ b.p.h from b.p.G.darts.bound _)
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul (by unfold depth;omega) (b.a.short ..)
  · rename_i n
    apply Nat.le_trans (Rect.carve_grid ..)
    apply Nat.le_trans ((b.data j k h (fun e => n (congrArg _ e))).dimension (b.a.valid k h).block)
    have v := QFast.log_mono (show b.p.rim k ≤ b.p.h from b.p.G.darts.bound _)
    have p := Nat.mul_le_mul (show 6*(depth (b.p.rim k)+1) ≤ 6*(b.p.h.log2+2)
      by unfold depth;omega) (Nat.add_le_add (b.a.short L j) (b.a.short L k))
    rw [←Nat.two_mul,←Nat.mul_assoc] at p
    exact Nat.le_trans p (Nat.mul_le_mul_right _ (by omega))


end Planar.SCPU.Pane
namespace Planar.SCPU.Ctx
open Cell QPiece
variable {I : Type} {G : Ctx I} {b : I → Pane}
    {j k : ∀ i, (b i).p.F} {L : ∀ i, List (b i).p.V} {tag : I → Nat}

abbrev PanePlot (G : Ctx I) (b : I → Pane) (tag : I → Nat)
    (R : ∀ i, List (Rect Unit (b i).p.V)) (L : ∀ i, List (b i).p.V) :=
  G.Plot (T:=fun _ => Unit) (V:=fun i => (b i).p.V)
    (fun i _ => tag i) (fun i => (b i).a.v) R (fun i => (L i).length)

theorem Window.same (z : G.Window b) (c : G.Idx tag)
    (s : ∀ i, j i ∈ (b i).a.holes) (m : G.Idx (fun i => (b i).a.f (j i)))
    (l : G.Fast (fun i => seq (fun x => nat ((b i).a.v x)) (L i)))
    (h : ∀ i x, x ∈ L i → (b i).p.active x) :
    G.Paid (fun i => seq (Rect.raw (fun _ => tag i) (b i).a.v)
      ((b i).diagonal (L i) (j i))) (fun i => (L i).length) := by
  have p := z.survey
  apply (p.offsets (j:=j) l h m).bind
  let H := G.extend (fun i => seq nat ((b i).a.offsets (L i) (j i)))
  have a : Access G H id := (Access.refl G).ext
  have r := p.rim (j:=j) (Access.refl G) s m
  have u := (p.pull a).points (j:=j) (L:=L) h s (m.ext _)
  exact (cutHalf (G:=H) (T:=fun _ => Unit) (g:=fun i _ => tag i) (t:=fun _ => ())
    u (c.ext _) (r.ext _) (fun i => (b i).a.valid _ (h i))
    (fun i => QBox.diagonal (b i).model ((b i).a.line (j i)) ((b i).a.valid _ (h i))) H.here.right).le
      (fun _ => Atlas.short ..)

theorem Window.other (z : G.Window b) (c : G.Idx tag)
    (s : ∀ i, j i ∈ (b i).a.holes) (m : G.Idx (fun i => (b i).a.f (j i)))
    (t : ∀ i, k i ∈ (b i).a.holes) (n : G.Idx (fun i => (b i).a.f (k i)))
    (d : ∀ i, j i ≠ k i)
    (l : G.Fast (fun i => seq (fun x => nat ((b i).a.v x)) (L i)))
    (h : ∀ i x, x ∈ L i → (b i).p.active x) :
    G.Paid (fun i => seq (Rect.raw (fun _ => tag i) (b i).a.v)
      ((b i).annular (L i) (j i) (k i))) (fun i => (L i).length) := by
  have p := z.survey
  apply ((p.offsets (j:=j) l h m).pair (p.offsets (j:=k) l h n)).bind
  let H := G.extend (fun i => pair (seq nat ((b i).a.offsets (L i) (j i)))
    (seq nat ((b i).a.offsets (L i) (k i))))
  have a : Access G H id := (Access.refl G).ext
  have r := p.rim (j:=j) a s (m.ext _)
  have y := p.rim (j:=k) a t (n.ext _)
  have u := (p.pull a).points (j:=j) (L:=L) h s (m.ext _)
  have v := (p.pull a).points (j:=k) (L:=L) h t (n.ext _)
  have w := (z.pull a).bands (j:=j) (k:=k) (L:=L) s (m.ext _) t (n.ext _) d h
  apply (cutBands (G:=H) (T:=fun _ => Unit) (g:=fun i _ => tag i) (t:=fun _ => ())
    u v (c.ext _) r y (fun i => (b i).a.valid _ (h i))
    (fun i => (b i).a.valid _ (h i)) w H.here.right.left H.here.right.right).double
  intro i;dsimp only [id]
  have := (b i).a.short (L i) (j i)
  have := (b i).a.short (L i) (k i)
  omega


theorem Window.cross (z : G.Window b) (c : G.Idx tag)
    (s : ∀ i, j i ∈ (b i).a.holes) (m : G.Idx (fun i => (b i).a.f (j i)))
    (t : ∀ i, k i ∈ (b i).a.holes) (n : G.Idx (fun i => (b i).a.f (k i)))
    (l : G.Fast (fun i => seq (fun x => nat ((b i).a.v x)) (L i)))
    (h : ∀ i x, x ∈ L i → (b i).p.active x) :
    G.PanePlot b tag (fun i => (b i).cross (L i) (j i) (k i)) L := by
  apply Plot.ofCover _ (fun i => (b i).pair_ok (j i) (k i) (h i))
  · apply Bound.product ((Small.const G 12).mul (z.survey.h.2.log.add (Small.const G 2)))
    exact fun i => Nat.le_trans ((b i).span _ _ _ (h i)) (Nat.mul_le_mul_left _ (Nat.le_succ _))
  apply branch (m.eq n)
  · apply Paid.same ((z.same c s m l h).use Subtype.val)
    intro i;rw [Pane.cross,ite_eq_left (of_decide_eq_true i.property)]
  · let d := {i // decide ((b i).a.f (j i) = (b i).a.f (k i)) = false}
    let r : d → I := Subtype.val
    have q : ∀ i : d, j i.val ≠ k i.val := fun i e =>
      of_decide_eq_false i.property (congrArg _ e)
    apply Paid.same ((z.pull (Access.use G r)).other (L:=fun i => L (r i))
      (j:=fun i => j (r i)) (k:=fun i => k (r i))
      (c.use r) (fun _ => s _) (m.use r) (fun _ => t _) (n.use r) q (l.use r) (fun _ => h _))
    intro i;rw [Pane.cross,ite_eq_right (of_decide_eq_false i.property)]

abbrev atHole (G : Ctx I) (b : I → Pane) :=
  G.atItem (A:=fun i => (b i).p.F) (fun i => (b i).a.holes)
    (fun i j => nat ((b i).a.f j))

theorem Window.face (z : G.Window b) :
    (G.atHole b).Idx (fun i => (b i.i).a.f i.x) :=
  ⟨(G.atHole b).here.right,
    (z.survey.face.pull (show Access G (G.atHole b) Item.i from item_access ..)).count
      (fun i => i.x)⟩

theorem Window.along (z : G.Window b) (c : G.Idx tag)
    (s : ∀ i, j i ∈ (b i).a.holes) (m : G.Idx (fun i => (b i).a.f (j i)))
    (l : G.Fast (fun i => seq (fun x => nat ((b i).a.v x)) (L i)))
    (h : ∀ i x, x ∈ L i → (b i).p.active x) :
    G.PanePlot b tag (fun i => (b i).along (L i) (j i)) L := by
  have q : Access G (G.atHole b) Item.i := item_access ..
  apply Plot.repeatSmall (A:=fun i => (b i).p.F) (L:=fun i => (b i).a.holes)
    (code:=fun i j => nat ((b i).a.f j)) z.survey.holes z.survey.small _ _
    (fun i => (b i).cross (L i) (j i))
  exact (z.pull q).cross (L:=fun i => L i.i) (j:=fun i => j i.i) (k:=fun i => i.x)
    (c.pull q) (fun _ => s _) (m.pull q) (fun i => i.mem) z.face (l.pull q) (fun _ => h _)

theorem Window.tiling (z : G.Window b) (c : G.Idx tag)
    (l : G.Fast (fun i => seq (fun x => nat ((b i).a.v x)) (L i)))
    (h : ∀ i x, x ∈ L i → (b i).p.active x) :
    G.PanePlot b tag (fun i => (b i).tiling (L i)) L := by
  have q : Access G (G.atHole b) Item.i := item_access ..
  apply Plot.repeatSmall (A:=fun i => (b i).p.F) (L:=fun i => (b i).a.holes)
    (code:=fun i j => nat ((b i).a.f j)) z.survey.holes z.survey.small _ _
    (fun i => (b i).along (L i))
  exact (z.pull q).along (L:=fun i => L i.i) (j:=fun i => i.x)
    (c.pull q) (fun i => i.mem) z.face (l.pull q) (fun _ => h _)

end Planar.SCPU.Ctx
