module

public import Diameter.NoFive
public import Diameter.Voronoi

@[expose] public section

/-!
# Biased sites in a directed planar metric

A threshold test may use its own additive bias. We need no pendant
vertices. In a proposed shattering, singleton witnesses force every
site to own itself, including with zero lengths or arbitrary ties.
-/

namespace Diameter.Balls

open Planar.QCircuit

theorem first_min (w : Nat → Int) (k : Nat) (pos : 0 < k) :
    ∃ i, i < k ∧ ∀ j, j < k → i ≠ j → Ahead i j (w i) (w j) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases z : k = 0
    · exact ⟨0,by omega,by intro j h neq; omega⟩
    obtain ⟨i,ik,least⟩ := ih (by omega)
    by_cases smaller : w k < w i
    · refine ⟨k,by omega,?_⟩
      intro j jl ne
      left
      by_cases ij : i = j
      · subst j; exact smaller
      have := least j (by omega) ij
      unfold Ahead at this
      omega
    refine ⟨i,by omega,?_⟩
    intro j jl ne
    by_cases jk : j = k
    · subst j; unfold Ahead; omega
    exact least j (by omega) ne

variable {V D F : Type} {G : Graph V} {δ : V → V → Int}
    {A : Layout V D} {face : D → F} {n h f : Nat}
    {u v : V} {i j : Nat} {b : Nat → Int} {site : Nat → V}

def cost (δ : V → V → Int) (site : Nat → V) (b : Nat → Int) (x : V) (i : Nat) :=
  δ x (site i) + b i

structure Cells (δ : V → V → Int) (site : Nat → V) (b : Nat → Int) where
  color : V → Nat
  small : ∀ x, color x < 5
  best : ∀ x i, i < 5 → color x ≠ i →
    Ahead (color x) i (cost δ site b x (color x)) (cost δ site b x i)

theorem partition (δ : V → V → Int) (site : Nat → V) (b : Nat → Int) :
    Nonempty (Cells δ site b) := by
  have h := fun x => first_min (cost δ site b x) 5 (by decide)
  exact ⟨⟨fun x => (h x).choose,fun x => (h x).choose_spec.1,
    fun x => (h x).choose_spec.2⟩⟩

namespace Cells

variable (C : Cells δ site b)

theorem lowest (x : V) (i : Nat) (small : i < 5) :
    cost δ site b x (C.color x) ≤ cost δ site b x i := by
  by_cases eq : C.color x = i
  · rw [eq]; exact Int.le_refl _
  have := C.best x i small eq
  unfold Ahead at this
  omega

theorem follow (dist : Realizes G δ) {w : Int}
    (path : Walk G u v w) (tie : δ u (site i) = w + δ v (site i)) (owns : C.color u = i) :
    C.color v = i := by
  by_cases lose : C.color v ≠ i
  · have hit := C.best v i (owns ▸ C.small u) lose
    have back := C.best u (C.color v) (C.small v) (by omega)
    rw [owns] at back
    apply False.elim
    apply ahead_exclusive back
    apply ahead_move hit (t:=w)
    · unfold cost
      have lead := (dist u (site (C.color v))).2 _
        (path.append (dist v (site (C.color v))).1)
      omega
    · unfold cost; omega
  exact Classical.byContradiction (fun h => lose h)

theorem linked (dist : Realizes G δ) (draw : Drawn G A) (i : Nat) :
    A.Connected (fun x => C.color x = i) := by
  apply dist.connected draw (site i)
  intro a z w e tight own
  exact C.follow dist (.one e) tight own

theorem holds (dist : Realizes G δ) {r : Int}
    (inside : cost δ site b u i ≤ r) (small : i < 5)
    (other : ∀ k, k < 5 → cost δ site b u k ≤ r → k = i) :
    C.color (site i) = i := by
  have win := other _ (C.small u) (Int.le_trans (C.lowest u i small) inside)
  exact C.follow dist (dist u (site i)).1 (by rw [dist.self,Int.add_zero]) win

/-- Follow an optimal path to one of a pair of isolated sites. Its
assigned color must stay among the pair. -/
theorem touch (dist : Realizes G δ) (draw : Drawn G A)
    (own : C.color (site j) = j) (small : j < 5) (ne : i ≠ j) (start : C.color u = i)
    {r : Int} (hit : cost δ site b u j ≤ r)
    (alone : ∀ k, k < 5 → cost δ site b u k ≤ r → k = i ∨ k = j) :
    Minor.Contact A C.color i j := by
  have go (x y : V) (t : Int) (p : Walk G x y t) (endp : y = site j)
      (prefixLen : Int) (q : Walk G u x prefixLen)
      (sum : δ u (site j) = prefixLen + t) (now : C.color x = i) :
      Minor.Contact A C.color i j := by
    induction p generalizing prefixLen with
    | nil => rw [endp,own] at now; omega
    | @step x z y w t e step ih =>
      subst y
      have q' := q.append (Walk.one e)
      have only : C.color z = i ∨ C.color z = j := by
        apply alone _ (C.small z)
        have price := C.lowest z j small
        have opt := (dist z (site j)).2 _ step
        have lead := (dist u (site (C.color z))).2 _
          (q'.append (dist z (site (C.color z))).1)
        unfold cost at *
        omega
      rcases only with still|changed
      · exact ih rfl _ q' (by omega) still
      obtain ⟨d,a,c⟩ := draw x z w e
      exact ⟨d,by rw [a,now],by rw [c,changed]⟩
  exact go _ _ _ (dist u (site j)).1 rfl 0 (.nil _) (by omega) start

end Cells

/-- Arbitrary thresholds for the five marks would produce a partition
of the spherical map into a forbidden complete family. -/
theorem no_shatter (sphere : A.Sphere face n h f) (dist : Realizes G δ)
    (draw : Drawn G A) (site : Nat → V) (b : Nat → Int)
    (traces : ∀ P : Nat → Prop, ∃ u r, ∀ i, i < 5 → (cost δ site b u i ≤ r ↔ P i)) :
    False := by
  obtain ⟨C⟩ := partition δ site b
  have own (i : Nat) (m : i < 5) : C.color (site i) = i := by
    obtain ⟨u,r,h⟩ := traces (· = i)
    exact C.holds dist ((h i m).mpr rfl) m (fun _ w => (h _ w).mp)
  apply Minor.no_five sphere (c:=C.color)
  refine ⟨C.small,C.linked dist draw,?_⟩
  intro i j mi mj ne
  obtain ⟨u,r,h⟩ := traces (fun k => k = i ∨ k = j)
  have one := (h i mi).mpr (.inl rfl)
  have two := (h j mj).mpr (.inr rfl)
  have pair := fun k m => (h k m).mp
  rcases pair (C.color u) (C.small u) (Int.le_trans (C.lowest u i mi) one) with lhs|rhs
  · exact C.touch dist draw (own j mj) mj ne lhs two pair
  · obtain ⟨d,a,z⟩ := C.touch dist draw (own i mi) mi (Ne.symm ne) rhs one
      (fun k m e => (pair k m e).symm)
    exact ⟨A.rev d,z,by rw [Layout.End,sphere.dual,a]⟩

end Diameter.Balls
