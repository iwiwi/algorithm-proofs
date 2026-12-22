module
public import Reach.SlotTable

@[expose] public section

/-! A four-word address block per named vertex. No pair-of-vertex
address space is needed by the contact identifiers. -/
namespace Reach.Naming
open Flux Tape Thirds
variable {V Y E J : Type} {p : Ends V E} {q : Ends Y J}
    {r : Dart E → Dart E} {s : Dart J → Dart J} {M : Signal (Dart E)} {N : Signal (Dart J)}
    {a : V → Nat} {b : Y → Nat} {x : Dart E} {y : Dart J}

variable {g : Dart E → Nat} {h : Dart J → Nat} {D : PredV Nat}

def point (p : Ends V E) (a : V → Nat) (g : Dart E → Nat) : Point V E → Nat
  | .inl v => 4*a v
  | .inr x => 4*a (site p x) + g x + 1

theorem row (m : Assigned p g) (a : V → Nat) (z : Point V E) :
    point p a g z / 4 = a (owner p z) := by
  cases z with
  | inl v => rw [point,owner]; omega
  | inr x => rw [point,owner]; have := m.small x; omega

theorem addresses (m : Assigned p g) {n : Nat} (l : ∀ v, a v < n) (z : Point V E) :
    point p a g z < 4*n := by
  have := row m a z
  have := l (owner p z)
  omega

theorem point_inj (i : Inject a) (m : Assigned p g) : Inject (point p a g) := by
  intro z w e
  have same : owner p z = owner p w :=
    i ((row m a z).symm.trans ((congrArg (· / 4) e).trans (row m a w)))
  rcases z with v|x <;> rcases w with u|y <;> simp only [owner] at same <;>
    rw [point,point,same] at e
  · rw [same]
  · omega
  · omega
  exact congrArg Sum.inr (m.inj x y same (by omega))

def physical (D : PredV Nat) (z : Nat) := D (4*(z/4))

theorem ownership (m : Assigned p g) (a : V → Nat) (D : PredV Nat) :
    tracks p (point p a g) D (physical D) := by
  intro z
  rw [physical,row m]; rfl

theorem common (m : Assigned p g) (n : Assigned q h)
    {v : V} (l : overlap p (point p a g) (VertexTree.labels q (point q b h) ones) v) :
    ∃ w, a v = b w := by
  classical
  obtain ⟨z,rfl,e⟩ := l
  rw [VertexTree.labels,decide_eq_true_eq] at e
  obtain ⟨u,t,_⟩ := e
  exact ⟨owner q u,(row m a z).symm.trans ((congrArg (· / 4) t.symm).trans (row n b u))⟩

theorem same_name (e : respects p q a b g h) (k : key p a x = key q b y) :
    point q b h (.inr y) = point p a g (.inr x) := by
  have t : a (site p x) = b (site q y) := (Prod.mk.inj k).1
  rw [point,point,e x y k,t]

theorem remap_slots (m : Assigned p g) (u : Signal E) :
    Assigned (rev p u) (g ∘ remap u) := by
  refine ⟨fun _ => m.small _,?_⟩
  intro x y a k
  rw [same,same] at a
  have q := m.inj _ _ a k
  exact (again u x).symm.trans ((congrArg (remap u) q).trans (again u y))

end Reach.Naming
