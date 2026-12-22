module
public import Planar.SStars

@[expose] public section

namespace Planar.SCPU

namespace Pane
variable (b : Pane) (L X : List b.p.V)

noncomputable def full :=
  b.tiling L ++ (Rect.stars (L++X) X ++ (Rect.stars (L++X) X).map Rect.flip)

theorem complete (h : ∀ x ∈ L, b.p.active x) :
    Rect.Tiling (fun _ => b.cost) (b.full L X)
      (fun _ x y => x ∈ L++X ∧ y ∈ L++X) := by
  apply ((b.tiled h).merge ((Rect.star_tiles (L++X) X b.cost).merge
    (Rect.star_tiles (L++X) X (fun x y => b.cost y x)).flip)).change
  intro _ x y; simp only [List.mem_append];grind
end Pane

namespace Ctx
open Cell
variable {I : Type} {G : Ctx I} {b : I → Pane}
    {L X : ∀ i, List (b i).p.V} {tag : I → Nat}

theorem Plot.bind {T V : I → Type} {g : ∀ i, T i → Nat} {e : ∀ i, V i → Nat}
    {R : ∀ i, List (Rect (T i) (V i))} {s : I → Nat} {v : I → Cell}
    (p : G.Paid v s) (z : (G.extend v).Plot g e R s) : G.Plot g e R s :=
  ⟨p.bind z.write,z.cards,z.dim⟩

theorem Window.full (z : G.Window b) (c : G.Idx tag)
    (l : G.Fast (fun i => seq (fun x => nat ((b i).a.v x)) (L i)))
    (h : ∀ i x, x ∈ L i → (b i).p.active x)
    (xs : G.Fast (fun i => seq (fun x => nat ((b i).a.v x)) (X i)))
    (u : G.Small (fun i => (X i).length)) :
    G.PanePlot b tag (fun i => (b i).full (L i) (X i)) L := by
  apply (z.tiling (L:=L) c l h).merge
  let e := fun i => (b i).a.v
  let V := fun i => (b i).p.V
  let Y := fun i => L i ++ X i
  apply Plot.bind (append (A:=V) (L:=L) (R:=X) (code:=fun i x => nat (e i x)) l xs)
  let H := G.extend (fun i => seq (fun x => nat (e i x)) (Y i))
  have a := Plot.stars (G:=H) (V:=V) (e:=e) (X:=X) (L:=Y)
    (c.ext _) (xs.ext _) H.here.right u
  have f : H.Bound (fun i => (Y i).length) (fun i => (L i).length) :=
    ((Bound.self H _).add (Bound.constant (G:=H) u)).shrink (by simp [Y])
  exact (a.weaken f).merge (a.flip.weaken f)

end Ctx
end Planar.SCPU
