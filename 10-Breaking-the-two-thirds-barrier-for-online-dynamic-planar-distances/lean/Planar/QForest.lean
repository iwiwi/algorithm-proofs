module
public import Planar.QDrain
public import Planar.QChart

@[expose] public section

namespace Planar.QCircuit.Layout
open Planar.Target Planar.QOrder
open scoped Classical

variable {V F D : Type} {n h f pad : Nat} {A : Layout V D} {face : D → F}
  {d e : D} {p : D → Int} {S : D → Prop}

theorem Sphere.witness (G : A.Sphere face n h f) : Nonempty D := by
  apply Classical.byContradiction
  intro no
  have nz : n = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro e
    obtain ⟨d,_⟩ := G.stars.full (G.vertices.val ⟨0,e⟩)
    exact no ⟨d⟩
  have fz : f = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro e
    obtain ⟨d,_⟩ := G.regions.full (G.faces.val ⟨0,e⟩)
    exact no ⟨d⟩
  have := G.euler
  omega

theorem Tree.divider (a : A.Tree) (on : a.on d) :
    ∃ P, A.Cut P d ∧ ∀ e, a.on e → A.Cut P e → A.Edge e d := by
  rcases on with u|u
  · have v : d = a.pick (A.vertex d) := u.2.symm
    exact ⟨_,(a.separate u.1 (.inl u)).mpr (.inl v),
      fun e t h => by rw [v]; exact (a.separate u.1 t).mp h⟩
  · have v : d = A.rev (a.pick (A.vertex (A.rev d))) := by rw [u.2,a.dual]
    refine ⟨_,(a.separate u.1 (.inr u)).mpr (.inr v),?_⟩
    intro e t h
    rcases (a.separate u.1 t).mp h with z|z
    · exact .inr (by rw [z,u.2])
    · exact .inl (z.trans v.symm)

theorem forest_of_split (G : A.Sphere face n h f) (sym : A.Sym S)
    (split : ∀ d, S d → ∃ P, A.Cut P d ∧ ∀ e, S e → A.Cut P e → A.Edge e d) :
    A.Forest S := by
  have spans : (A.mirror face).Spans (fun d => ¬ S d) := by
    intro P step x y a
    apply Classical.byContradiction
    intro b
    have all (d) (c : A.Cross face P d) : S d := by
      apply Classical.byContradiction
      intro bad
      apply c
      apply propext
      refine ⟨step _ bad,?_⟩
      have r : P (face (A.rev d)) → P (face (A.rev (A.rev d))) :=
        step _ (fun t => bad ((sym d).mpr t))
      rwa [G.dual] at r
    obtain ⟨d,h⟩ := change G.toValid.mirror a b
    obtain ⟨P,v,k⟩ := split d (all _ h)
    obtain ⟨e,c,p,ne⟩ := another G.toValid G.darts v h
    exact ne (k e (all _ p) c)
  obtain ⟨d⟩ := G.witness
  obtain ⟨b,_,sub,_⟩ := bfs G.toValid.mirror spans (fun e => not_congr (sym e)) (face d)
  obtain ⟨a,_,p⟩ := dual_pair G b (A.vertex d)
  exact ⟨a,fun _ k => (p.cover _).resolve_right (fun h => sub _ h k)⟩

theorem Forest.restrict {X Y Z : Type} {B : Layout X Y} {g : Y → Z}
    (G : B.Sphere g n h f) (old : A.Forest S) (sym : A.Sym S)
    (v : X → V) (e : Y → D) (tail : ∀ d, v (B.vertex d) = A.vertex (e d))
    (rev : ∀ d, e (B.rev d) = A.rev (e d)) (one : ∀ d u, e d = e u → d = u) :
    B.Forest (fun d => S (e d)) := by
  obtain ⟨a,all⟩ := old
  refine forest_of_split G (fun d => by rw [rev]; exact sym _) ?_
  intro d s
  obtain ⟨P,c,k⟩ := a.divider (all _ s)
  have atEdge (u) : B.Cut (P ∘ v) u ↔ A.Cut P (e u) := by simp [Cut,End,tail,rev]
  refine ⟨_,(atEdge d).mpr c,?_⟩
  intro u hu t
  rcases k _ (all _ hu) ((atEdge _).mp t) with z|z
  · exact .inl (one _ _ z)
  · exact .inr (one _ _ (z.trans (rev _).symm))

theorem Generic.restrict {X Y Z : Type} {B : Layout X Y} {g : Y → Z}
    (ok : A.Valid face) (G : B.Sphere g n h f) (old : A.Generic pad p)
    (v : X → V) (e : Y → D) (tail : ∀ d, v (B.vertex d) = A.vertex (e d))
    (rev : ∀ d, e (B.rev d) = A.rev (e d)) (one : ∀ d u, e d = e u → d = u)
    (inj : ∀ x y, v x = v y → x = y) : B.Generic pad (p ∘ e) := by
  refine ⟨fun d => by simp only [Function.comp_apply,rev,old.1 (e d)],?_⟩
  intro q
  let lift (t : V) := if h : ∃ x, v x = t then q h.choose else 0
  have val (x) : lift (v x) = q x := by
    have h : ∃ y, v y = v x := ⟨x,rfl⟩
    rw [show lift (v x) = q h.choose by simp [lift,h],inj _ _ h.choose_spec]
  have fg := (old.2 lift).restrict G (flat_sym ok old.1 _ _) v e tail rev one
  have r : B.Flat pad (p ∘ e) q = fun d => A.Flat pad p lift (e d) := by
    funext d
    simp only [Flat,Function.comp_apply,grad,End,←rev,←tail,val]
  rw [r]
  exact fg

end Planar.QCircuit.Layout

namespace Planar.QPiece.Chart
open Planar.QCircuit.Layout
variable {p q : Piece} {pad : Nat} {W : p.D → Int}

theorem generic (c : Chart p q) (old : p.A.Generic pad W) : q.A.Generic pad (W ∘ c.d) :=
  old.restrict p.G.toValid q.G c.v c.d c.vertex c.reverse c.one c.unique

end Planar.QPiece.Chart
