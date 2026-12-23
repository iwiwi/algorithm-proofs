module

public import Diameter.Rotation.QWitness

@[expose] public section

/- Adapted from the rotation-system library in
   Breaking the Two-Thirds Barrier for Online Dynamic Planar Distances
   (Apache License 2.0). Modified for Lean 4.37 and the module system.
   See NOTICE and LICENSE. -/

namespace Planar.QCircuit.Layout
open Planar.Target

variable {V D F : Type} {A : Layout V D} {face : D → F} {n h f : Nat}

theorem Pair.euler {a : A.Tree} {b : (A.mirror face).Tree}
    (ab : Pair a b) (I : Index V n) (J : Index D h) (K : Index F f) :
    2*(n+f) = h+4 := by
  obtain ⟨xs,xs1,xs2,mx⟩ := a.size I
  obtain ⟨ys,ys1,ys2,my⟩ := b.size K
  have good : (xs++ys).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨xs1,ys1,?_⟩
    rintro d md e me rfl
    exact ab.disjoint _ ((mx _).mp md) ((my _).mp me)
  have all (d) : d ∈ xs ++ ys ↔ d ∈ J.list := by
    rw [List.mem_append,mx,my]
    exact ⟨fun _ => J.all _,fun _ => ab.cover _⟩
  have eq := (perm_of_unique good J.unique all).length_eq
  rw [List.length_append,J.length] at eq
  omega

theorem Spans.same_cut {P Q : V → Prop} {S : D → Prop} (net : A.Spans S)
    (eq : ∀ d, S d → (A.Cut P d ↔ A.Cut Q d)) (x y : V) (e : P x = P y) :
    Q x = Q y := by
  let L v := P v = Q v
  have step (d) (h : S d) : L (A.vertex d) ↔ L (A.End d) := by
    have h := eq d h
    unfold Cut at h
    unfold L
    by_cases u : P (A.vertex d) <;> by_cases v : P (A.End d) <;>
      by_cases w : Q (A.vertex d) <;> by_cases t : Q (A.End d) <;> simp_all
  have diff := uniform (P:=L) net step x y
  unfold L at diff
  rw [e] at diff
  by_cases v : P y <;> by_cases w : Q x <;> by_cases t : Q y <;> simp_all

theorem Tree.distinguish (a : A.Tree) {x y}
    (eq : ∀ z, z ≠ a.root → a.Under z x = a.Under z y) : x = y := by
  have every : ∀ z, a.Under z x = a.Under z y := by
    intro z
    by_cases e : z = a.root
    · rw [e]; exact propext ⟨fun _ => a.start _,fun _ => a.start _⟩
    exact eq z e
  have l : a.Under x y := Eq.mp (every x) .self
  have r : a.Under y x := Eq.mpr (every y) .self
  exact Classical.byContradiction fun ne => Nat.not_le_of_lt (l.lt ne) r.le

namespace Restriction
variable (s : A.Restriction face)

theorem trees (I : Index D h) : ∃ a : s.small.Tree, ∃ b : (s.small.mirror s.label).Tree,
    b.Within a.outside := by
  obtain ⟨d,p⟩ := s.has
  let ok := s.valid I
  obtain ⟨a,_,_,_⟩ := bfs ok (full ok) (fun _ => Iff.rfl) (s.origin ⟨d,p⟩)
  obtain ⟨b,_,u,_⟩ := bfs ok.mirror (a.co_span ok (I.subtype _)) a.sym_out (s.label ⟨d,p⟩)
  exact ⟨_,_,u⟩

theorem partition (G : A.Sphere face n h f) :
    ∃ a : s.small.Tree, ∃ b : (s.small.mirror s.label).Tree, Pair a b := by
  obtain ⟨a,b,sub⟩ := s.trees G.darts
  refine ⟨a,b,⟨fun d ha hb => sub d hb ha,fun d => ?_⟩⟩
  by_cases t : a.on d
  · exact .inl t
  right
  obtain ⟨Q,_,prop⟩ := s.projected G a d t
  apply Classical.byContradiction
  intro no
  have quiet : ∀ e, b.on e →
      (Q (s.label e) ↔ Q (s.label (s.small.rev e))) := by
    intro e hit
    apply Iff.of_eq
    apply Classical.byContradiction
    intro ne
    rcases (prop _ (sub e hit)).mp ne with rfl|rfl
    · exact no hit
    · exact no ((b.sym d).mpr hit)
  have h := uniform (P:=Q) (b.spans (s.valid G.darts).mirror) quiet
  exact (prop d t).mpr (.inl rfl) (propext (h _ _))

theorem sphere (G : A.Sphere face n h f) :
    ∃ c, Nonempty (s.small.Sphere s.label (G.vertices.count (A.Active s.keep))
      (G.darts.count s.keep) c) := by
  obtain ⟨a,b,p⟩ := s.partition G
  let ok := s.valid G.darts
  let I := G.vertices.subtype (A.Active s.keep)
  let J := G.darts.subtype s.keep
  let K := J.faceKeys ok.regions
  exact ⟨_,⟨⟨ok,I,J,K,p.euler I J K⟩⟩⟩

/-- Faces are exactly the components joined by deleting edges. -/
theorem labels (G : A.Sphere face n h f) (x y : s.Dart) :
    s.label x = s.label y ↔ s.Same (face x.val) (face y.val) := by
  refine ⟨s.glue G.darts,fun h => ?_⟩
  obtain ⟨a,b,sub⟩ := s.trees G.darts
  apply b.distinguish
  intro z nz
  have u := sub _ (.inl (b.up_pick nz))
  obtain ⟨Q,k,p⟩ := s.projected G a _ u
  apply (b.spans (s.valid G.darts).mirror).same_cut _ _ _ (k _ _ h)
  intro d e
  exact (p _ (sub _ e)).trans (b.separate nz e).symm

end Restriction
end Planar.QCircuit.Layout
