module

public import Diameter.RimMinor

@[expose] public section

namespace Diameter.Minor

open Planar.QCircuit Planar.Target

variable {V D F : Type} {A : Layout V D} {face : D → F}
  {c : V → Nat} {n h f : Nat}

theorem rotate_four {d : Nat → D} (ok : A.Valid face)
    (same : ∀ j, j < 4 → face (d 0) = face (d j))
    (corners : ∀ j, j < 4 → c (A.vertex (d j)) = j+1) :
    ∃ L : A.Listing face 4,
      (∀ i, i < 4 → 0 < c (L.point i) ∧ c (L.point i) < 5) ∧
      ∀ i j, i < j → j < 4 → c (L.point i) ≠ c (L.point j) := by
  let t (i : Nat) := offset A.next (d 0) (d i)
  have t0 : t 0 = 0 := offset_start _ _
  have inj (i j : Nat) (a : i < 4) (b : j < 4) (eq : t i = t j) : i = j := by
    have id := offset_inj ((ok.regions.iff _ _).mp (same i a))
      ((ok.regions.iff _ _).mp (same j b)) eq
    have u := corners i a
    rw [id,corners j b] at u
    omega
  have ab : t 1 ≠ t 2 := fun h => Nat.noConfusion (Nat.succ.inj (inj 1 2 (by decide) (by decide) h))
  have ac : t 1 ≠ t 3 := fun h => by have := inj 1 3 (by decide) (by decide) h; omega
  have bc : t 2 ≠ t 3 := fun h => by have := inj 2 3 (by decide) (by decide) h; omega
  have sorted : ∃ i j k, 0 < i ∧ i < 4 ∧ j < 4 ∧ k < 4 ∧ t i < t j ∧ t j < t k := by
    rcases Nat.lt_or_ge (t 1) (t 2) with a|a
    · rcases Nat.lt_or_ge (t 2) (t 3) with b|b
      · exact ⟨1,2,3,by omega⟩
      rcases Nat.lt_or_ge (t 1) (t 3) with l|l
      · exact ⟨1,3,2,by omega⟩
      · exact ⟨3,1,2,by omega⟩
    rcases Nat.lt_or_ge (t 1) (t 3) with b|b
    · exact ⟨2,1,3,by omega⟩
    rcases Nat.lt_or_ge (t 2) (t 3) with l|l
    · exact ⟨2,3,1,by omega⟩
    · exact ⟨3,2,1,by omega⟩
  obtain ⟨i,j,k,p,u,v,w,a,b⟩ := sorted
  have zero : 0 < t i := by
    by_cases h : t i = t 0
    · have := inj i 0 u (by decide) h; omega
    omega
  let idx (s : Nat) := if s = 0 then 0 else if s = 1 then i else if s = 2 then j else k
  have small (l) : idx l < 4 := by unfold idx; repeat' first | split | omega
  have strict (l r) (lt : l < r) (ub : r < 4) : t (idx l) < t (idx r) := by
    unfold idx
    repeat' first | split | omega
  let L : A.Listing face 4 := ⟨d 0,fun s => d (idx s),fun j _ => same _ (small j),strict⟩
  have actual (l) : c (L.point l) = idx l+1 := corners _ (small _)
  refine ⟨L,?_,?_⟩
  · intro l _
    rw [actual]
    have := small l
    omega
  intro l r lr ub
  have st := strict l r lr ub
  rw [actual,actual]
  intro eq
  have same : idx l = idx r := by omega
  rw [same] at st
  omega

/-- A sphere cannot be partitioned into five connected, pairwise
touching nonempty color classes. -/
theorem no_five (sphere : A.Sphere face n h f) (cl : Complete A c) : False := by
  let s := remove cl sphere.toValid
  obtain ⟨_,⟨map⟩⟩ := s.sphere sphere
  obtain ⟨d,corners,same⟩ := four_points cl sphere
  let col : s.Vertex → Nat := fun v => c v.val
  obtain ⟨L,range,distinct⟩ := rotate_four (c:=col) map.toValid same corners
  have edge (i j : Nat) (lt : i < j) (hi : j < 4) :=
    kept_edges cl sphere.toValid (Nat.ne_of_gt (range i (by omega)).1)
      (Nat.ne_of_gt (range j hi).1) (range i (by omega)).2 (range j hi).2
      (distinct _ _ lt hi)
  let P := fun x => col x = col (L.point 0) ∨ col x = col (L.point 2)
  have conn : ∀ i, s.small.Connected (fun x => col x = i) :=
    kept_classes cl sphere.toValid
  have left : s.small.Component P (L.point 0) (L.point 2) :=
    complete_path conn (edge 0 2 (by decide) (by decide)) rfl rfl (fun _ => id)
  have right : s.small.Component (Layout.Neg P) (L.point 1) (L.point 3) := by
    apply complete_path conn (edge 1 3 (by decide) (by decide)) rfl rfl
    intro x h
    have := distinct 0 1 (by decide) (by decide)
    have := distinct 0 3 (by decide) (by decide)
    have := distinct 1 2 (by decide) (by decide)
    have := distinct 2 3 (by decide) (by decide)
    unfold Layout.Neg P
    omega
  exact L.separate map (by decide) (by decide) (by decide) (by decide) left right

end Diameter.Minor
