module
public import Reach.LayerCost

@[expose] public section

/-! Selecting parents from strictly descending labels constructs a spanning tree. -/
namespace Reach.Paths
open Wagner _root_.Reach.Sep Flux Tape
variable {V X E : Type} {G T : Rel V} {r : V} {d : V → Nat} {x y z : X}

variable {D F : Rel V} {u v : V}

theorem construct_span (rho : V → Nat) (link : endAt D r) (z : rho r = 0)
    (next : ∀ v, endAt D v → v ≠ r →
      ∃ u, D u v ∧ rho u < rho v ∧ F u v) :
    ∃ T, Span D T r rho ∧ ∀ u v, T u v → F u v := by
  have w (v) : ∃ u, endAt D v → v ≠ r → D u v ∧ rho u < rho v ∧ F u v := by
    by_cases h : endAt D v ∧ v ≠ r
    · obtain ⟨u,t⟩ := next _ h.1 h.2
      exact ⟨u,fun _ _ => t⟩
    exact ⟨r,fun a b => (h ⟨a,b⟩).elim⟩
  obtain ⟨p,k⟩ := Classical.axiomOfChoice w
  let R := fun u v => endAt D v ∧ v ≠ r ∧ p v = u
  have e (x y) (t : R x y) : D x y ∧ rho x < rho y ∧ F x y := t.2.2 ▸ k y t.1 t.2.1
  refine ⟨R,⟨⟨link,z,fun x y t => ⟨⟨_,(e x y t).1⟩,t.1⟩,fun x y t => (e x y t).2.1,
    fun _ _ _ t q => t.2.2.symm.trans q.2.2,?_⟩,fun _ _ t => (e _ _ t).1⟩,
    fun _ _ t => (e _ _ t).2.2⟩
  intro v a
  induction g : rho v using Nat.strongRecOn generalizing v with
  | ind n ih =>
    by_cases b : v = r
    · subst v; exact .nil
    obtain ⟨m,l,_⟩ := k v a b
    exact (ih _ (Nat.lt_of_lt_of_eq l g) _ ⟨_,m⟩ rfl).step ⟨a,b,rfl⟩

def better (G : Rel V) (r u v : V) :=
  level G r u < level G r v ∨
    (level G r u = level G r v ∧ steps G r u < steps G r v)

theorem better.trans {w} (h : better G r u v) (e : better G r v w) : better G r u w := by
  unfold better at *
  omega

theorem better.ne (h : better G r u v) : u ≠ v := by
  rintro rfl
  unfold better at h; omega

noncomputable def depth (G : Rel V) (r v : V) := size (fun u => better G r u v)

theorem better.strict [Listed V] (h : better G r u v) : depth G r u < depth G r v :=
  size_lt (fun _ k => better.trans k h) ⟨u,h,fun e => e.ne rfl⟩

theorem start_level (G : Rel V) (r : V) : level G r r = 0 :=
  Nat.eq_zero_of_le_zero (at_most (.start : Turn G r 0 0 r))

theorem start_steps (G : Rel V) (r : V) : steps G r r = 0 := by
  unfold steps
  rw [start_level]
  exact Nat.eq_zero_of_le_zero (least_le (.start : Turn G r 0 0 r))

theorem start_depth [Listed V] (G : Rel V) (r : V) : depth G r r = 0 := by
  apply count_zero
  rintro ⟨x,h⟩
  unfold better at h
  rw [start_steps,start_level] at h
  omega

end Reach.Paths
