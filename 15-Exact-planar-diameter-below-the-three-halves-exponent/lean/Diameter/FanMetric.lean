module

public import Diameter.LayerList

@[expose] public section

/-!
# A directed outer ring with a fan at each vertex

No assumptions about uniqueness of shortest paths are imposed.
Incidences are named at the head, so the dart of a forward arc
is the reverse of the corresponding exterior incidence.
-/

namespace Diameter.Layers

open Planar.QCircuit Multiple Polygon

variable {V D F : Type} {A : Layout V D} {s : Nat → V} {m i j : Nat}
  {inner : V → Bool} {entry : Nat → D} {E : Int} {w : D → Int}
  {x : V} {a : Int}

structure Ring (A : Layout V D) (m : Nat) (s : Nat → V) (inner : V → Bool)
    (entry : Nat → D) (E : Int) : Prop where
  pos : 0 < E
  distinct : ∀ i j, i < m → j < m → s i = s j → i = j
  outside : ∀ x, inner x = false ↔ ∃ i, i < m ∧ x = s i
  next : ∀ i, i < m → A.vertex (A.rev (entry i)) = s i ∧
      A.End (A.rev (entry i)) = s (prev m i)

structure Safe (A : Layout V D) (m : Nat) (s : Nat → V) (inner : V → Bool)
    (entry : Nat → D) (E : Int) (w : D → Int) : Prop extends
      Ring A m s inner entry E where
  nonneg : ∀ d, 0 ≤ w d
  forward : ∀ i, i < m → w (A.rev (entry i)) = E
  incoming : ∀ i, i < m → ∀ d, A.vertex d = s i →
    d = A.rev (entry i) ∨ E * m ≤ w d
  close : ∀ i, i < m → ∀ x, inner x = true →
    ∃ c, c < E ∧ Walk (network A w) (s i) x c

theorem length_bound (hi : i < m) (hj : j < m) : steps m i j < m := by
  unfold steps
  split <;> omega

theorem length_pos (hi : i < m) (_hj : j < m) (ne : i ≠ j) : 0 < steps m i j := by
  unfold steps
  split <;> omega

namespace Safe

variable (u : Safe A m s inner entry E w)
include u

theorem rim (hi : i < m) : inner (s i) = false :=
  (u.outside _).mpr ⟨i,hi,rfl⟩

theorem nonnegative {y : V} (p : Walk (network A w) x y a) : 0 ≤ a := by
  apply p.nonnegative
  rintro _ _ _ ⟨e,_,_,rfl⟩
  exact u.nonneg e

theorem cost_lt (hi : i < m) (hj : j < m) : E * (steps m i j : Int) < E * m :=
  Int.mul_lt_mul_of_pos_left (by exact_mod_cast length_bound hi hj) u.pos

theorem route {j : Nat} (hi : i < m) (hj : j < m) :
    Walk (network A w) (s i) (s j) (E * (steps m i j : Int)) := by
  by_cases eq : i = j
  · subst j
    simp [steps]; exact .nil _
  have p := route hi (prev_lt hj)
  have q : network A w (s (prev m j)) (s j) E :=
    ⟨_,(u.next j hj).2,(u.next j hj).1,u.forward j hj⟩
  rw [steps_add hi hj eq,Int.natCast_add,Int.natCast_one,Int.mul_add,Int.mul_one]
  exact p.append (.one q)
termination_by steps m i j
decreasing_by have := steps_add hi hj eq; omega

theorem floor (hi : i < m) (p : Walk (network A w) (s i) x a) :
    0 ≤ a ∧ ∀ j, j < m → x = s j → E * (steps m i j : Int) ≤ a := by
  apply p.snoc_induction (fun y b => 0 ≤ b ∧ ∀ j, j < m → y = s j →
    E * (steps m i j : Int) ≤ b)
  · refine ⟨by omega,fun j hj eq => ?_⟩
    have := u.distinct i j hi hj eq
    subst j; simp [steps]
  rintro _ _ c _ ⟨lo,ind⟩ ⟨d,rfl,rfl,rfl⟩
  have non := u.nonneg d
  refine ⟨by omega,fun j hj eq => ?_⟩
  by_cases same : i = j
  · subst j; simp [steps]; omega
  rcases u.incoming _ hj d eq with rfl|huge
  · have b := ind _ (prev_lt hj) (u.next j hj).2
    rw [steps_add hi hj same,Int.natCast_add,Int.natCast_one,Int.mul_add,Int.mul_one,
      u.forward j hj]
    omega
  have := u.cost_lt hi hj
  omega

theorem metric (hi : i < m) (hj : j < m) :
    Shortest (network A w) (s i) (s j) (E * (steps m i j : Int)) :=
  ⟨u.route hi hj,fun _ p => (u.floor hi p).2 _ hj rfl⟩

theorem apex (hi : i < m) (p : Walk (network A w) (s i) x a) (small : a < E)
    (rim : inner x = false) : x = s i := by
  obtain ⟨j,hj,rfl⟩ := (u.outside _).mp rim
  by_cases same : i = j
  · rw [same]
  have b := (u.floor hi p).2 j hj rfl
  have e := Int.mul_le_mul_of_nonneg_left
    (show (1 : Int) ≤ steps m i j by have := length_pos hi hj same; omega)
    (Int.le_of_lt u.pos)
  rw [Int.mul_one] at e
  omega

theorem enter {d : D} (hi : i < m) (hx : A.vertex d = s i) : E ≤ w d := by
  rcases u.incoming _ hi d hx with rfl|big
  · rw [u.forward _ hi]; exact Int.le_refl _
  have b := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ m by omega)
    (Int.le_of_lt u.pos)
  rw [Int.mul_one] at b
  omega

end Safe
end Diameter.Layers
