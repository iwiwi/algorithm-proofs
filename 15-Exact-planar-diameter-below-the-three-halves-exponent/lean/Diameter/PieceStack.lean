module

public import Diameter.Polygon

@[expose] public section

/-!
# Two stacks for the polygon merge

A stack covers the unvisited part of its chain. At each successive
endpoint, all later final neighbors on this chain are in the first
remaining piece. Discarding an edge replaces its piece by its children.
-/

namespace Diameter.Polygon

abbrev Test := Nat → Nat → Nat → Nat → Meter Bool
abbrev Stack := List (Nat × Tree)

def weight : Stack → Nat
  | [] => 0
  | (_,t)::s => t.nodes + weight s

inductive Green (p g : Edges) (m : Nat) : Nat → Stack → Prop where
  | nil : Green p g m m []
  | cons {a c t s} : Fits g a c t →
    (∀ j, a < j → j ≤ m → p a j → j ≤ c) →
    Green p g m c s → Green p g m a ((c,t)::s)

inductive Red (p h : Edges) (m : Nat) : Nat → Stack → Prop where
  | nil : Red p h m (m+1) []
  | cons {b d t s} : Fits h d b t →
    (∀ j, m < j → j < b → p j b → d ≤ j) →
    Red p h m d s → Red p h m b ((d,t)::s)

/-- Only the two long diagonals of a sorted quadruple are queried.
A true answer chooses the first with the third. -/
structure Merge (p g h : Edges) (l m r : Nat) (q : Test) (fee : Nat) : Prop where
  full : Filled p
  green : Filled g
  red : Filled h
  left : ∀ {a c}, l ≤ a → c ≤ m → p a c → g a c
  right : ∀ {d b}, m < d → b ≤ r → p d b → h d b
  cost : ∀ {a i j b}, l ≤ a → a < i → i < j → j < b → b ≤ r →
    (q a i j b).work ≤ fee
  yes : ∀ {a i j b}, l ≤ a → a < i → i < j → j < b → b ≤ r →
    p a j → (q a i j b).out = true
  no : ∀ {a i j b}, l ≤ a → a < i → i < j → j < b → b ≤ r →
    p i b → (q a i j b).out = false
  stopLeft : ∀ {a d c b i}, l ≤ a → a < d → d < c → c ≤ m → m < b → b ≤ r →
    g a d → g d c → g a c → (q a d c b).out = true →
    a < i → i ≤ m → p i b → c ≤ i
  stopRight : ∀ {a d c b i}, l ≤ a → a ≤ m → m < d → d < c → c < b → b ≤ r →
    h d c → h c b → h d b → (q a d c b).out = false →
    m < i → i < b → p a i → i ≤ d

variable {p g h : Edges} {l m r fee a b c d : Nat} {q : Test}
  {t u : Tree} {s : Stack}

theorem Green.le (k : Green p g m a s) : a ≤ m := by
  induction k with
  | nil => exact Nat.le_refl _
  | cons f _ _ ih => exact Nat.le_trans (Nat.le_of_lt f.lt) ih

theorem Red.gt (k : Red p h m b s) : m < b := by
  induction k with
  | nil => omega
  | cons f _ _ ih => exact Nat.lt_trans ih f.lt

theorem Green.cut (k : Green p g m a ((c,.fork d t u)::s))
    (M : Merge p g h l m r q fee) (lo : l ≤ a) (mb : m < b) (hi : b ≤ r)
    (lose : (q a d c b).out = false) :
    Green p g m a ((d,t)::(c,u)::s) := by
  cases k with
  | cons f gate rest =>
    cases f with
    | fork ac ad dc =>
      have e₁ := ad.lt
      have e₂ := dc.lt
      have cm := rest.le
      refine .cons ad ?_ (.cons dc ?_ rest)
      · intro j aj jm edge
        have jc := gate j aj jm edge
        have ne : j ≠ c := by
          rintro rfl
          have win := M.yes lo e₁ e₂ (by omega) hi edge
          simp [win] at lose
        apply Nat.le_of_not_gt; intro dj
        exact M.green.separate e₁ dj (by omega) (M.left lo jm edge) dc.edge
      intro j dj jm edge
      apply Nat.le_of_not_gt; intro cj
      exact M.green.separate e₁ e₂ cj ac (M.left (by omega) jm edge)

theorem Red.cut (k : Red p h m b ((d,.fork c t u)::s))
    (M : Merge p g h l m r q fee) (lo : l ≤ a) (am : a ≤ m) (hi : b ≤ r)
    (lose : (q a d c b).out = true) :
    Red p h m b ((c,u)::(d,t)::s) := by
  cases k with
  | cons f gate rest =>
    cases f with
    | fork db dc cb =>
      have e₁ := dc.lt
      have e₂ := cb.lt
      have md := rest.gt
      refine .cons cb ?_ (.cons dc ?_ rest)
      · intro j mj jb edge
        have dj := gate j mj jb edge
        have ne : j ≠ d := by
          rintro rfl
          have win := M.no lo (by omega) e₁ e₂ hi edge
          simp [win] at lose
        apply Nat.le_of_not_gt; intro jc
        exact M.red.separate (by omega) jc e₂ dc.edge (M.right mj hi edge)
      intro j mj jc edge
      apply Nat.le_of_not_gt; intro jd
      exact M.red.separate jd e₁ e₂ (M.right mj (by omega) edge) db

theorem Green.size (k : Green p g m a s) : weight s ≤ 2 * (m-a) := by
  induction k with
  | nil => simp [weight]
  | cons f _ rest ih =>
    have := rest.le
    have := f.lt
    have := f.size
    simp only [weight]
    omega

theorem Red.size (k : Red p h m b s) : weight s ≤ 2 * (b-(m+1)) := by
  induction k with
  | nil => simp [weight]
  | cons f _ rest ih =>
    have := rest.gt
    have := f.lt
    have := f.size
    simp only [weight]
    omega

end Diameter.Polygon
