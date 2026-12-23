module

public import Std

@[expose] public section

/-!
# Walks and last visits

A signed length is allowed. The arguments about shortest walks require the
displayed witnesses of optimality and work even in the presence of ties.
-/

namespace Diameter

/-- A directed edge relation indexed by signed length. -/
abbrev Graph (V : Type) := V → V → Int → Prop

/-- A finite directed walk and its total cost, including the empty walk. -/
inductive Walk {V : Type} (G : Graph V) : V → V → Int → Prop
  | nil (v : V) : Walk G v v 0
  | step {u v w : V} {c d : Int} : G u v c → Walk G v w d → Walk G u w (c + d)

/-- A finite distance is attained and lower-bounds every walk. -/
def Shortest {V : Type} (G : Graph V) (u v : V) (d : Int) : Prop :=
  Walk G u v d ∧ ∀ c, Walk G u v c → d ≤ c

/-- An infinite answer means there is an unreachable ordered pair.
A finite diameter bounds every shortest distance and is attained. -/
def IsDiameter {V : Type} (G : Graph V) : Option Int → Prop
  | none => ∃ u v, ∀ d, ¬ Walk G u v d
  | some D => (∀ u v, ∃ d, Walk G u v d ∧ d ≤ D) ∧ (∃ u v, Shortest G u v D)

variable {V : Type} {G H : Graph V} {u v w : V} {c d : Int}

theorem Walk.append (p : Walk G u v c) (q : Walk G v w d) : Walk G u w (c+d) := by
  induction p with
  | nil => simpa using q
  | step e _ ih => rw [Int.add_assoc]; exact .step e (ih q)

theorem Walk.lift (p : Walk H u v c) (sub : ∀ x y a, H x y a → G x y a) :
    Walk G u v c := by
  induction p with
  | nil => exact .nil _
  | step e _ ih => exact .step (sub _ _ _ e) ih

/-- A target region has ports and a local subgraph. Every edge entering
a nonport of the region comes from the region and is available locally. -/
structure Region {V : Type} (G H : Graph V) where
  inside : V → Prop
  port : V → Prop
  sub : ∀ x y a, H x y a → G x y a
  closed : ∀ x y a, G x y a → inside y → ¬port y → inside x ∧ H x y a

/-- A walk ending in a region is local, or splits into a global prefix
and a local suffix from a port. The prefix may cross the boundary often. -/
theorem Walk.split (p : Walk G u v d) (R : Region G H) (hv : R.inside v) :
    (R.inside u ∧ ¬R.port u ∧ Walk H u v d) ∨
    ∃ b i j, R.port b ∧ Walk G u b i ∧ Walk H b v j ∧ d = i + j := by
  induction p with
  | nil x =>
    by_cases b : R.port x
    · exact .inr ⟨x, 0, 0, b, .nil _, .nil _, rfl⟩
    exact .inl ⟨hv, b, .nil _⟩
  | @step x y z a t e _ ih =>
    rcases ih hv with ⟨hy, ny, q⟩ | ⟨b, i, j, hb, p, q, h⟩
    · obtain ⟨hx, eh⟩ := R.closed x y a e hy ny
      by_cases bx : R.port x
      · exact .inr ⟨x, 0, a+t, bx, .nil _, .step eh q, (Int.zero_add _).symm⟩
      exact .inl ⟨hx, bx, .step eh q⟩
    · exact .inr ⟨b, a+i, j, hb, .step e p, q, by omega⟩

/-- Across a separator the minimum of global prefix plus local suffix
is exact. An arbitrary walk via any port is a valid upper bound. -/
theorem Shortest.split (p : Shortest G u v d) (R : Region G H)
    (hu : ¬R.inside u ∨ R.port u) (hv : R.inside v) :
    (∃ b i j, R.port b ∧ Shortest G u b i ∧ Shortest H b v j ∧ d = i + j) ∧
    (∀ b i j, R.port b → Walk G u b i → Walk H b v j → d ≤ i + j) := by
  have lower (b : V) (i j : Int) (_ : R.port b) (q : Walk G u b i) (r : Walk H b v j) :=
    p.2 _ (q.append (r.lift R.sub))
  refine ⟨?_, lower⟩
  rcases p.1.split R hv with ⟨a, b, _⟩ | ⟨b, i, j, hb, q, r, h⟩
  · exact (hu.elim (fun n => n a) b).elim
  refine ⟨b, i, j, hb, ⟨q, ?_⟩, ⟨r, ?_⟩, h⟩
  · intro x s
    have := lower _ _ _ hb s r
    omega
  · intro x s
    have := lower _ _ _ hb q s
    omega

end Diameter
