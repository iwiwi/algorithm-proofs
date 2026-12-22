module
public import Reach.Core

@[expose] public section

/-! Preservation by connected fibers, including port rings and bidirectional
spokes. Only a path of the bidirectional rim links is needed. -/
namespace Reach
variable {V W U : Type} {G : Rel V} {K : Rel W}
  {repr : V → W} {home : W → V}

/-- Each logical edge between distinct vertices has a physical walk.
Self arcs can be omitted. -/
structure Expansion (G : Rel V) (K : Rel W) (repr : V → W) (home : W → V) : Prop where
  identity : ∀ x, home (repr x) = x
  forwards : ∀ x y, G x y → x ≠ y → Path K (repr x) (repr y)
  backwards : ∀ p q, K p q → Path G (home p) (home q)

theorem Path.map {E : Rel V} {s t : V} (f : V → W)
    (h : ∀ a b, E a b → Path K (f a) (f b)) (r : Path E s t) :
    Path K (f s) (f t) := by
  induction r with
  | nil => exact .nil
  | step _ e ih => exact ih.trans (h _ _ e)

theorem Expansion.lift (model : Expansion G K repr home)
    {x y : V} (r : Path G x y) : Path K (repr x) (repr y) := by
  refine r.map repr ?_
  intro x y e
  by_cases eq : x = y
  · subst y; exact .nil
  · exact model.forwards _ _ e eq

theorem Expansion.project (model : Expansion G K repr home)
    {x y : W} (r : Path K x y) : Path G (home x) (home y) :=
  r.map home model.backwards

theorem Expansion.iff (model : Expansion G K repr home) (x y : V) :
    Path G x y ↔ Path K (repr x) (repr y) := by
  refine ⟨model.lift,fun r => ?_⟩
  simpa only [model.identity] using model.project r

theorem Expansion.compose (m : Expansion G K repr home)
    {L : Rel U} {p : W → U} {q : U → W} (n : Expansion K L p q) :
    Expansion G L (p ∘ repr) (home ∘ q) where
  identity := by intro x; simp only [Function.comp_apply,n.identity,m.identity]
  forwards := fun _ _ e ne => n.lift (m.forwards _ _ e ne)
  backwards := fun _ _ e => m.project (n.backwards _ _ e)

def chain (K : Rel W) (p : W) : List W → Prop
  | [] => True
  | q :: L => K p q ∧ K q p ∧ chain K q L

theorem along {p q : W} {L : List W} (c : chain K p L) (h : q ∈ p::L) :
    Path K p q ∧ Path K q p := by
  induction L generalizing p with
  | nil =>
    simp at h
    subst q
    exact ⟨.nil,.nil⟩
  | cons u tail ih =>
    rcases List.mem_cons.mp h with eq | h
    · subst q; exact ⟨.nil,.nil⟩
    obtain ⟨e,g,s⟩ := c
    obtain ⟨first,last⟩ := ih s h
    exact ⟨(Path.edge e).trans first,last.step g⟩

theorem rings (ports : V → List W)
    (identity : ∀ x, home (repr x) = x)
    (rim : ∀ x, chain K (repr x) (ports x))
    (radials : ∀ x y, G x y → x ≠ y →
       ∃ a b, a ∈ repr x :: ports x ∧ b ∈ repr y :: ports y ∧ K a b)
    (real : ∀ a b, K a b → home a = home b ∨ G (home a) (home b)) :
    Expansion G K repr home where
  identity := identity
  forwards := by
    intro x y e ne
    obtain ⟨a,b,ax,by',k⟩ := radials x y e ne
    exact (((along (rim x) ax).1).step k).trans (along (rim y) by').2
  backwards := by
    intro a b e
    rcases real a b e with eq|arc
    · rw [eq]; exact .nil
    · exact .edge arc

theorem spokes (identity : ∀ x, home (repr x) = x)
    (spoke : ∀ p, Path K (repr (home p)) p ∧ Path K p (repr (home p)))
    (cover : ∀ x y, G x y → x ≠ y → ∃ a b, home a = x ∧ home b = y ∧ K a b)
    (real : ∀ a b, K a b → home a = home b ∨ G (home a) (home b)) :
    Expansion G K repr home where
  identity := identity
  forwards := by
    intro x y e ne
    obtain ⟨a,b,rfl,rfl,k⟩ := cover x y e ne
    exact ((spoke a).1.step k).trans (spoke b).2
  backwards := by
    intro a b e
    rcases real a b e with eq|arc
    · rw [eq]; exact .nil
    · exact .edge arc

/-- A frontier contains the opened leaves, the maximal unopened subtrees
and all strips joining different members. -/
theorem answer {I : Type} {P Q : I → Rel W} {A B : I → PredV W}
    {T : PredV W} (model : Expansion G (join P) repr home)
    (c : Cover P A T) (d : Cover Q B T)
    (exactParts : ∀ i x y, T x → T y → (Path (P i) x y ↔ Path (Q i) x y))
    (x y : V) (hx : T (repr x)) (hy : T (repr y)) :
    Path G x y ↔ Path (join Q) (repr x) (repr y) :=
  (model.iff x y).trans (c.replace d exactParts hx hy)

end Reach
