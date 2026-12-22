module
public import Reach.PlanarComponent

@[expose] public section

/-! Equivalence of the model’s excluded-minor promise and the existence of finite component maps with certified rotations and Euler counts. -/
namespace Reach.Planarity
open Flux
variable {V F E I : Type} {p : Ends V E} {d : Ends F E} {q : Ends I E}
  {L A B C : List E} {U : List V} {W : List F} {X : List I}
  {e a b : E} {x y : V} {i j : I} {r : Nat}
open Pairs Tape Wagner
variable {n : Nat} {X : Model.Graph n} {L : List (Raw n)} {a b : Raw n}
  {x y : Fin n}

theorem Covered.exclude {G : Rel I} {i j : I} (g : Covered X L) (edge : G i j)
    (proper : ∀ p q, G p q → p ≠ q) (reach : ∀ t, Path G i t)
    (ban : ∀ a : Raw n, ¬minor G (whole a.p a.L)) :
    ¬minor G (Model.undirected X) := by
  rintro ⟨B,c,d,t⟩
  obtain ⟨v,w,m,k,e⟩ := t i j edge
  have n₀ : v ≠ w := fun eq => proper _ _ edge (d _ _ _ m (eq.symm ▸ k))
  obtain ⟨a,u,z,b,_⟩ := g.lift v w n₀ e
  have next {p q} (s : G p q) (h : ∃ l : a.V, B p (a.label l)) : ∃ l : a.V, B q (a.label l) := by
    obtain ⟨l,f⟩ := h
    obtain ⟨v,w,y,r,o⟩ := t p q s
    have ne : v ≠ w := fun eq => proper _ _ s (d _ _ _ y (eq.symm ▸ r))
    obtain ⟨l',rfl,_⟩ := g.trace u ((c p).2 _ v f y) rfl
    obtain ⟨s,rfl,_⟩ := g.follow u l' o ne
    exact ⟨_,r⟩
  have found : ∀ p, ∃ x : a.V, B p (a.label x) := by
    intro p
    induction reach p with
    | nil => exact ⟨site a.p z,by simpa only [b] using m⟩
    | step _ h ih => exact next h ih
  have locate (p) (x) (h : B p x) : ∃ v : a.V, a.label v = x := by
    obtain ⟨l,f⟩ := found p
    obtain ⟨s,y,_⟩ := g.trace u ((c p).2 _ x f h) rfl
    exact ⟨_,y⟩
  apply ban a
  refine ⟨fun p l => B p (a.label l),?_,fun p q x => d _ _ _,?_⟩
  · intro p
    refine ⟨found p,?_⟩
    intro x y t h
    obtain ⟨s,r,v⟩ := g.trace u ((c p).2 _ _ t h) rfl
    rwa [a.inject r] at v
  intro p q e
  obtain ⟨x,y,i,j,k⟩ := t p q e
  have h : x ≠ y := fun eq => proper _ _ e (d _ _ _ i (eq.symm ▸ j))
  obtain ⟨l,rfl⟩ := locate p _ i
  obtain ⟨o,rfl,w⟩ := g.follow u l k h
  exact ⟨l,o,i,j,w⟩

theorem surface_planar (h : Surface X) : Model.planar X := by
  obtain ⟨L,d,r⟩ := h
  have c : Covered X L := ⟨d,fun _ _ m => (r _ _ m).mp⟩
  constructor
  · apply c.exclude (G:=K5) (i:=0) (j:=1) (by decide) (fun _ _ h => h) _
      (fun a => (sphere_allowed a.sphere a.edge).1)
    intro x
    by_cases h : (0 : Fin 5) = x
    · exact h ▸ Path.nil
    exact .edge h
  apply c.exclude (G:=K33) (i:=0) (j:=3) (by decide)
    (fun _ _ h => by unfold K33 at h; omega) _
    (fun a => (sphere_allowed a.sphere a.edge).2)
  intro x
  by_cases h : 3 ≤ x.val
  · exact .edge (.inl ⟨by decide,h⟩)
  exact (Path.edge (E:=K33) (x:=0) (y:=3) (by decide)).step (.inr ⟨by omega,by decide⟩)

theorem planar_iff_surface (X : Model.Graph n) : Model.planar X ↔ Surface X :=
  ⟨planar_surface,surface_planar⟩

end Reach.Planarity
