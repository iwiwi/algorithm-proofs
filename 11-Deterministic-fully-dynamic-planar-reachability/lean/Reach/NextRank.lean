module
public import Reach.DepthSuffices

@[expose] public section

/-! Cyclic numerical successor determines an injective permutation with one orbit, independently of the spacing of the keys. -/
namespace Reach.Chords
open Wagner Flux Tape
variable {X Y : Type} {a b c d x y z : X} {f g : X → X}
  {s t u : Rig X}

variable {k : X → Nat}

theorem Next.diff (p : Next k x a) (q : Next k y a) (h : k x < k y) : False := by
  obtain ⟨v,w⟩ := next_lt p h
  rcases q with ⟨u,_⟩|⟨_,u⟩
  · omega
  have := u x; omega

theorem Next.one (i : Inject k) (p : Next k x a) (q : Next k x b) : a=b := by
  apply i
  rcases p with ⟨p,w⟩|⟨p,w⟩ <;> rcases q with ⟨q,v⟩|⟨q,v⟩
  · exact Nat.le_antisymm (w b q) (v a p)
  · exact False.elim (Nat.not_lt_of_ge (q _) p)
  · exact False.elim (Nat.not_lt_of_ge (p _) q)
  exact Nat.le_antisymm (w b) (v a)

theorem next_inj (i : Inject k) (p : ∀ x, Next k x (f x)) : Inject f := by
  intro x y h
  rcases Nat.lt_trichotomy (k x) (k y) with q|q|q
  · exact False.elim ((p x).diff (h.symm ▸ p y) q)
  · exact i q
  exact False.elim ((p y).diff (h ▸ p x) q)

theorem next_rise (i : Inject k) (p : ∀ x, Next k x (f x)) {x : X} (h : k x ≤ k y) :
    Orbit f x y := by
  rcases Nat.lt_or_eq_of_le h with q|q
  · have d := next_lt (p x) q
    exact (orbit_edge _ _).trans (next_rise i p d.2)
  rw [i q]; exact .nil
termination_by k y-k x
decreasing_by omega

theorem next_linear [Listed X] (i : Inject k) (p : ∀ x, Next k x (f x)) : Linear f k := by
  refine ⟨?_,i,p⟩
  intro x y
  rcases Nat.le_total (k x) (k y) with h|h
  · exact next_rise i p h
  exact orb_rev (next_inj i p) (next_rise i p h)

end Reach.Chords
