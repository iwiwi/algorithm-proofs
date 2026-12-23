module

public import Diameter.Rotation.QIntegral

@[expose] public section

/- Adapted from the rotation-system library in
   Breaking the Two-Thirds Barrier for Online Dynamic Planar Distances
   (Apache License 2.0). Modified for Lean 4.37 and the module system.
   See NOTICE and LICENSE. -/

namespace Planar.QCircuit.Layout
open Planar.Target

variable {V D F : Type} {A : Layout V D} {face : D → F} {n h f : Nat}
  {a : A.Tree} {b : (A.mirror face).Tree} {P : V → Prop} {Q : F → Prop} {d e : D}

theorem another (ok : A.Valid face) (I : Index D h)
    (x : P (A.vertex d) ≠ P (A.End d)) (y : A.Cross face Q d) :
    ∃ i, P (A.vertex i) ≠ P (A.End i) ∧ A.Cross face Q i ∧ ¬ A.Edge i d := by
  classical
  apply Classical.byContradiction
  intro none
  let p := light ∘ P
  let q := light ∘ Q
  have z : ∀ i, i ≠ d → i ≠ A.rev d → A.flux face p q i = 0 := by
    intro i ne nr
    have diff : ¬ A.Edge i d := fun e => e.elim ne nr
    unfold flux
    by_cases eq : P (A.vertex i) = P (A.End i)
    · simp [p,eq]
    · have same : Q (face i) = Q (face (A.rev i)) :=
        Classical.byContradiction (fun no => none ⟨_,eq,no,diff⟩)
      simp [q,same]
  have total := cancel ok I p q
  rw [add_two I _ (Ne.symm (ok.different d)) z,flux_flip ok] at total
  have nz : A.flux face p q d ≠ 0 := Int.mul_ne_zero (distinct y) (distinct x)
  omega

theorem cross_either (ok : A.Valid face) (e : A.Edge d (b.pick y)) (ny : y ≠ b.root) :
    A.Cross face (b.Under y) d := by
  rcases e with rfl|rfl
  · exact b.enter ny
  · exact Cross.turn ok (b.enter ny)

/-- A dual subtree cuts the primal tree exactly on the unique tree
    path joining the endpoints of the dual parent dart. -/
theorem Pair.exchange (ab : Pair a b) (ok : A.Valid face) (I : Index D h)
    {x : V} (nx : x ≠ a.root) {y : F} (ny : y ≠ b.root) :
    A.Cross face (b.Under y) (a.pick x) ↔
      a.Under x (A.vertex (b.pick y)) ≠ a.Under x (A.End (b.pick y)) := by
  have h (i) (p : a.Under x (A.vertex i) ≠ a.Under x (A.End i))
      (q : A.Cross face (b.Under y) i) : A.Edge i (a.pick x) ∨ A.Edge i (b.pick y) := by
    rcases ab.cover i with u|u
    · exact .inl ((a.separate nx u).mp p)
    · exact .inr ((b.separate ny u).mp q)
  constructor
  · intro hy
    obtain ⟨i,p,q,ne⟩ := another ok I (a.enter nx) hy
    rcases (h i p q).resolve_left ne with rfl|rfl
    · exact p
    · rw [End,ok.dual] at p
      exact Ne.symm p
  · intro hx
    obtain ⟨i,p,q,ne⟩ := another (Q:=b.Under y) ok I hx (b.enter ny)
    rcases (h i p q).resolve_right ne with rfl|rfl
    · exact q
    · have t := q.turn ok
      rwa [ok.dual] at t

def Trail (a : A.Tree) (u v : V) (d : D) :=
  a.on d ∧ ∃ x, x ≠ a.root ∧ A.Edge d (a.pick x) ∧ a.Under x u ≠ a.Under x v

theorem Pair.boundary (ab : Pair a b) (ok : A.Valid face) (I : Index D h)
    {y : F} (ny : y ≠ b.root) (d) :
    A.Cross face (b.Under y) d ↔ A.Edge d (b.pick y) ∨
      Trail a (A.vertex (b.pick y)) (A.End (b.pick y)) d := by
  constructor
  · intro hit
    rcases ab.cover d with u|u
    · right
      refine ⟨u,?_⟩
      rcases u with p|p
      · refine ⟨_,p.1,.inl p.2.symm,(ab.exchange ok I p.1 ny).mp ?_⟩
        rwa [p.2]
      · refine ⟨_,p.1,.inr (by rw [p.2,ok.dual]),(ab.exchange ok I p.1 ny).mp ?_⟩
        rw [p.2]; exact hit.turn ok
    · exact .inl ((b.separate ny u).mp hit)
  · rintro (edge|⟨_,x,nx,edge,diff⟩)
    · exact cross_either ok edge ny
    · have h := (ab.exchange ok I nx ny).mpr diff
      rcases edge with rfl|rfl
      · exact h
      · exact h.turn ok

end Planar.QCircuit.Layout
