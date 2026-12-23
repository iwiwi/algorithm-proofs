module

public import Diameter.FanMetric

@[expose] public section

/-!
# Transporting a tree between two layer assignments

At interior vertices the distance changes by the scalar for
the source fan, with no alteration at the ring vertices.
-/

namespace Diameter.Layers

open Planar.QCircuit Multiple Polygon

variable {V D F : Type} {A : Layout V D} {s : Nat → V} {m i j : Nat}
  {inner : V → Bool} {entry : Nat → D} {E : Int} {w v : D → Int}
  {x : V} {a b Δ : Int} {t : A.Tree} {q : V → Int}

/-- The second assignment may be arbitrary on all other fans. -/
structure Shift (A : Layout V D) (inner : V → Bool) (E : Int) (x : V)
    (w v : D → Int) (Δ : Int) : Prop where
  same : ∀ d, inner (A.End d) → inner (A.vertex d) → v d = w d
  own : ∀ d, A.End d = x → inner (A.vertex d) →
    w d < E ∨ v d < E → v d = w d + Δ

def bump (inner : V → Bool) (Δ : Int) (x : V) : Int := if inner x then Δ else 0

theorem Shift.reverse (e : Shift A inner E x w v Δ) : Shift A inner E x v w (-Δ) := by
  refine ⟨fun d a b => (e.same d a b).symm,?_⟩
  intro d s h l
  have := e.own d s h l.symm
  omega

variable {u : Safe A m s inner entry E w}

theorem adjust (u : Safe A m s inner entry E w) (hi : i < m)
    (e : Shift A inner E (s i) w v Δ)
    (d : D) (p : Walk (network A w) (s i) (A.End d) a) (low : a + w d < E) :
    a + w d + bump inner Δ (A.vertex d) = a + bump inner Δ (A.End d) + v d := by
  have le := u.nonnegative p
  have disk : inner (A.vertex d) = true := by
    cases h : inner (A.vertex d)
    · obtain ⟨j,hj,eq⟩ := (u.outside _).mp h
      have := u.enter hj eq
      omega
    rfl
  unfold bump
  cases r : inner (A.End d)
  · have := u.nonneg d
    have own := u.apex hi p (by omega) r
    rw [e.own d own disk (.inl (by omega)),disk]
    simp; omega
  rw [e.same d r disk,disk]
  simp; omega

theorem lift (u : Safe A m s inner entry E w) (hi : i < m)
    (e : Shift A inner E (s i) w v Δ)
    (p : Walk (network A w) (s i) x a) (low : a < E) :
    Walk (network A v) (s i) x (a + bump inner Δ x) := by
  refine (p.snoc_induction (fun y c => Walk (network A w) (s i) y c ∧
    (c < E → Walk (network A v) (s i) y (c + bump inner Δ y))) ?_ ?_).2 low
  · exact ⟨.nil _,fun _ => by simp [bump,u.rim hi]; exact .nil _⟩
  rintro _ _ c _ ⟨p,ih⟩ ⟨d,rfl,rfl,rfl⟩
  refine ⟨p.append (.one ⟨d,rfl,rfl,rfl⟩),fun l => ?_⟩
  rw [adjust u hi e d p l]
  have := u.nonneg d
  exact (ih (by omega)).append (.one ⟨d,rfl,rfl,rfl⟩)

theorem agree (u : Safe A m s inner entry E w) (u' : Safe A m s inner entry E v)
    (hi : i < m) (e : Shift A inner E (s i) w v Δ)
    (f : Shortest (network A w) (s i) x a) (g : Shortest (network A v) (s i) x b) :
    a + bump inner Δ x = b := by
  cases h : inner x
  · obtain ⟨j,hj,rfl⟩ := (u.outside _).mp h
    have r := u.metric hi hj
    have t := u'.metric hi hj
    have := f.2 _ r.1
    have := g.2 _ t.1
    have := r.2 _ f.1
    have := t.2 _ g.1
    simp [bump,h]; omega
  obtain ⟨c,l,z⟩ := u.close _ hi _ h
  obtain ⟨d,r,y⟩ := u'.close _ hi _ h
  have := f.2 _ z
  have := g.2 _ y
  have p := f.2 _ (lift u' hi e.reverse g.1 (by omega))
  have t := g.2 _ (lift u hi e f.1 (by omega))
  simp [bump,h] at p t ⊢
  omega

theorem forced (u : Safe A m s inner entry E w) (hi : i < m)
    (tq : RootMetric t w q) (rt : t.root = s i)
    (hj : j < m) (ne : s j ≠ t.root) : t.pick (s j) = A.rev (entry j) := by
  rcases u.incoming _ hj _ (t.origin (s j)) with eq|big
  · exact eq
  have p := tq.shortest (s j)
  rw [rt] at p
  have := p.2 _ (u.route hi hj)
  have := u.cost_lt hi hj
  have := tq.step _ ne
  have := u.nonnegative (tq.path (t.parent (s j)))
  omega

theorem parent_rule (u : Safe A m s inner entry E w) (u' : Safe A m s inner entry E v)
    (hi : i < m) (e : Shift A inner E (s i) w v Δ)
    (tq : RootMetric t w q) (rt : t.root = s i) (ne : x ≠ t.root) :
    q x + bump inner Δ x = q (t.parent x) + bump inner Δ (t.parent x) + v (t.pick x) := by
  have step := tq.step x ne
  cases h : inner x
  · obtain ⟨j,hj,rfl⟩ := (u.outside _).mp h
    have p := forced u hi tq rt hj ne
    have y : t.parent (s j) = s (prev m j) := by
      rw [Layout.Tree.parent,p,(u.next _ hj).2]
    rw [p,u.forward _ hj] at step
    rw [step,p,u'.forward _ hj]
    simp [bump,y,u.rim (prev_lt hj),h]
  have a := tq.shortest x
  have parent := tq.path (t.parent x)
  rw [rt] at a parent
  obtain ⟨c,lc,p⟩ := u.close i hi _ h
  have low := Int.lt_of_le_of_lt (a.2 _ p) lc
  have adjusted := adjust u hi e (t.pick x) parent (by rw [←step]; exact low)
  rw [t.origin,←step] at adjusted
  exact adjusted

end Diameter.Layers
