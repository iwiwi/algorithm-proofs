module

public import Diameter.ContourCut

@[expose] public section

/-!
# Local rotation order inside a contour

Within the star of a vertex start just after the parent dart, or at
the designated start of the entire tour for the root. These orders
are subsequences of the contour. In the dual this gives the order
of occurrences on a prescribed face.
-/

namespace Diameter.PathOrder

open Planar.QCircuit Planar.Target Planar.QFace
open scoped Classical

variable {V D F : Type} {A : Layout V D} {face : D → F} {n h f m i j : Nat}
  {t : A.Tree} {x : V} {d e s : D}

noncomputable def first (t : A.Tree) (s : D) (x : V) : D :=
  if x = t.root then s else A.rot (t.pick x)

theorem first_at (ok : A.Valid face) (start : A.vertex s = t.root) (x : V) :
    A.vertex (first t s x) = x := by
  unfold first
  split
  · rw [start]; exact Eq.symm (by assumption)
  rw [ok.stars.fixed,t.origin]

theorem next_larger (S : A.Sphere face n h f) (start : A.vertex s = t.root)
    (atD : A.vertex d = x) (next : A.rot d ≠ first t s x) :
    rank t s d < rank t s (A.rot d) := by
  have no : ¬t.Up d := by
    intro up
    have ne : x ≠ t.root := atD ▸ up.1
    have eq := up.2
    rw [atD] at eq
    exact next (by rw [first,ite_eq_right ne,eq])
  have different : A.rot d ≠ s := by
    intro eq
    have rt : x = t.root := by rw [←atD,←S.stars.fixed d,eq,start]
    exact next (by rw [first,ite_eq_left rt,eq])
  by_cases use : t.on d
  · have rev := (show t.Up d ∨ t.Up (A.rev d) from use).resolve_left no
    have h := inside_bounds S start rev.1 (d:=A.rev d) .self
    rw [rev.2,S.dual] at h
    have step : contour t (A.rev d) = A.rot d := by
      rw [on_tree ((t.sym _).mp use),Layout.next,t.dual]
    rw [←step,rank_next S (fun e => different (step.symm.trans e))]
    omega
  rw [←skip use,rank_next S (fun e => different ((skip use).symm.trans e))]
  omega

theorem subsequence {r : D → Nat} (o : Orbits A.rot A.vertex)
    (beginAt : A.vertex s = x) (order : ∀ z, A.vertex z = x → A.rot z ≠ s → r z < r (A.rot z))
    (a : A.vertex d = x) (b : A.vertex e = x)
    (lt : offset A.rot s d < offset A.rot s e) : r d < r e := by
  have go := (o.iff _ _).mp (beginAt.trans b.symm)
  have increasing (i j) (ij : i < j) (hi : j ≤ offset A.rot s e) :
      r (visit A.rot s i) < r (visit A.rot s j) := by
    induction j with
    | zero => omega
    | succ j ih =>
      have ne : A.rot (visit A.rot s j) ≠ s :=
        Ne.symm (offset_ne go (by omega : 0 < j+1) hi)
      have atJ : A.vertex (visit A.rot s j) = x :=
        ((o.iff _ _).mpr (follows A.rot s j)).symm.trans beginAt
      have last := order _ atJ ne
      rw [visit]
      by_cases eq : i = j
      · rwa [eq]
      exact Nat.lt_trans (ih (by omega) (by omega)) last
  have result := increasing _ _ lt (Nat.le_refl _)
  rw [(offset_ok ((o.iff _ _).mp (beginAt.trans a.symm))).1,(offset_ok go).1] at result
  exact result

theorem star_less (S : A.Sphere face n h f) (start : A.vertex s = t.root)
    (a : A.vertex d = x) (b : A.vertex e = x) :
    offset A.rot (first t s x) d < offset A.rot (first t s x) e ↔
    rank t s d < rank t s e := by
  have hit := first_at S.toValid start x
  have ord := fun z (hz : A.vertex z = x) => next_larger S start hz
  refine ⟨subsequence S.stars hit ord a b,fun lt => ?_⟩
  apply Nat.lt_of_not_ge
  intro le
  rcases Nat.eq_or_lt_of_le le with eq|less
  · have same := offset_inj ((S.stars.iff _ _).mp (hit.trans b.symm))
      ((S.stars.iff _ _).mp (hit.trans a.symm)) eq
    rw [same] at lt
    omega
  have := subsequence S.stars hit ord b a less
  omega

/-- A possibly sparse, repeated-corner listing on one face still has
the prescribed cyclic order in the primal tour. -/
theorem outer_less (S : A.Sphere face n h f) (t : A.Tree) (L : A.Listing face m)
    (ij : i < j) (jm : j < m) :
    rank t L.first (L.atD i) < rank t L.first (L.atD j) := by
  obtain ⟨b,root,pair⟩ := Layout.coTree S t (face L.first)
  have start : (A.mirror face).vertex L.first = b.root := root.symm
  have a : (A.mirror face).vertex (L.atD i) = b.root := (L.same i (by omega)).symm.trans start
  have c : (A.mirror face).vertex (L.atD j) = b.root := (L.same j jm).symm.trans start
  have next := star_less S.mirror start a c
  rw [first,ite_eq_left rfl] at next
  have result := next.mp (L.later i j ij jm)
  unfold rank at *
  rwa [dual S.toValid pair]

end Diameter.PathOrder
