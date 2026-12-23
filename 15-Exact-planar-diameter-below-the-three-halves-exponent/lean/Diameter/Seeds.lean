module

public import Diameter.Cliques

@[expose] public section

/-!
# Fixed seed handles

There is one seed arc per component number. Replace parallel seeds by
their minimum and supply a sufficiently high arc to the other components.
All of these arcs have positive cost. Their endpoints are independent
of the goal, so the incidence index can be reused.
-/

namespace Diameter.Quotient

variable {V I : Type} {G : Graph V} {H : I → Graph V} {δ : V → V → Int}
  {z : Division G H} {n : Nat} {q : Diameter.Quotient z n} {s : V}

def fixed (q : Diameter.Quotient z n) : Graph Nat :=
  fun u v w => ∃ x y, z.edge x y w ∧ u = q.label x ∧ v = q.label y

def seeded (q : Diameter.Quotient z n) (cost : Nat → Int) : Graph Nat :=
  fun u v w => q.fixed u v w ∨ (u = n ∧ v < n ∧ w = cost v)

structure ValidSeed (q : Diameter.Quotient z n) (s : V) (cost : Nat → Int) (δ : V → V → Int) :
    Prop where
  positive : ∀ i, i < n → 0 < cost i
  high : ∀ i, i < n → q.price s δ i ≤ cost i
  low : ∀ x w, z.seed s x w → cost (q.label x) ≤ w+1

variable {cost : Nat → Int}

theorem ValidSeed.down (a : ValidSeed q s cost δ) :
    Simulates (q.seeded cost) (q.net s) id := by
  rintro u v w (⟨y,c,rfl,h,rfl,rfl⟩|e)
  · exact ⟨_,.one (.inr ⟨rfl,q.range y h.1,rfl⟩),a.low _ _ h⟩
  exact ⟨w,.one (.inl e),Int.le_refl _⟩

theorem ValidSeed.conditions (a : ValidSeed q s cost δ)
    (pos : ∀ u v w, G u v w → 0 ≤ w)
    {u v w} (e : q.seeded cost u v w) :
    u ≤ n ∧ v ≤ n ∧ 0 ≤ w ∧ (w = 0 → u ≤ v) := by
  rcases e with g|⟨rfl,h,rfl⟩
  · exact q.arc_conditions s pos (.inr g)
  have := a.positive v h
  omega

theorem ValidSeed.correct (a : ValidSeed q s cost δ)
    (dist : Realizes G δ) (opt : ∀ i, Attains (H i))
    {i : Nat} (hi : i ≤ n) : Shortest (q.seeded cost) n i (q.price s δ i) := by
  have lower (c : Int) (p : Walk (q.seeded cost) n i c) : q.price s δ i ≤ c := by
    apply p.snoc_induction (fun v u => q.price s δ v ≤ u) (by simp [price])
    rintro u v r t h (e|⟨rfl,k,rfl⟩)
    · exact Int.le_trans (q.feasible s dist (.inr e)) (Int.add_le_add_right h _)
    · rw [price,ite_eq_left rfl] at h
      have := a.high v k
      omega
  obtain ⟨c,w,le⟩ := (q.correct s dist opt hi).1.project a.down
  have eq := Int.le_antisymm (lower c w) le
  exact ⟨by rw [eq]; exact w,lower⟩

def Seeds (z : Division G H) (s : V) (ys : List (V × Int)) :=
  (∀ t ∈ ys, z.seed s t.1 t.2) ∧ (∀ x w, z.seed s x w → (x,w) ∈ ys)

end Diameter.Quotient
