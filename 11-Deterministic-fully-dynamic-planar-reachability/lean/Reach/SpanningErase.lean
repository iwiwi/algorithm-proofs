module
public import Reach.DartFaces

@[expose] public section

/-! Deleting excess edges from a drawing of a supergraph. It suffices
to supply one marked rotation at each used vertex and at least one
actual connection for each required adjacency. -/
namespace Reach.Wagner
open Flux Tape
variable {V X : Type} {G H : Rel V} {s : Rig X} {p : X → V}

def both (G : Rel V) := ∀ ⦃x y⦄, G x y → G y x
def clean (G : Rel V) := ∀ x, ¬G x x
def covers (s : Rig X) (p : X → V) (G : Rel V) := ∀ u v, G u v → ink s p u v

theorem covers_at (m : covers s p G) {u : V} (h : endAt G u) : ran p u := by
  obtain ⟨v,t⟩ := h
  obtain ⟨x,_,a,_⟩ := m _ _ t
  exact ⟨_,a⟩

theorem unpair_keep {a x : X} (on : s.t x ≠ x) (l : x ≠ a) (r : x ≠ s.t a) :
    ink (s.unpair a) p (p x) (p (s.t x)) :=
  ⟨x,by rw [s.unpair_other l r]; exact on,rfl,congrArg _ (s.unpair_other l r)⟩

theorem unpair_cover (b : both G) (m : covers s p G) (x : X)
    (alt : G (p x) (p (s.t x)) → ink (s.unpair x) p (p x) (p (s.t x))) :
    covers (s.unpair x) p G := by
  intro u v e
  obtain ⟨y,a,rfl,rfl⟩ := m u v e
  by_cases l : y = x
  · subst y; exact alt e
  by_cases r : y = s.t x
  · subst y
    rw [s.inv] at e ⊢
    exact ink_rev (alt (b e))
  exact unpair_keep a l r

theorem simplify [Listed X] (b : both G) (k : clean G) (c : linked G)
    (non : Nonempty X) (s : Rig X) (p : X → V) (star : locates s p)
    (hit : ∀ x, endAt G (p x)) (sub : covers s p G) (good : s.flat) :
    Nonempty (Drawing G) := by
  obtain ⟨u⟩ := non
  by_cases bad : ∃ x, s.t x ≠ x ∧ covers (s.unpair x) p G
  · obtain ⟨x,n,m⟩ := bad
    have live := linked_solid star sub hit c
    have pl := s.unpair_planar n (s.flat_planar good live u)
    exact simplify b k c ⟨u⟩ (s.unpair x) p star hit m ((s.unpair x).planar_flat pl u)
  have essential (x) (n : s.t x ≠ x) :
      G (p x) (p (s.t x)) ∧ ¬ ink (s.unpair x) p (p x) (p (s.t x)) := by
    apply Classical.byContradiction
    intro deny
    exact bad ⟨x,n,unpair_cover b sub x fun e => Classical.byContradiction fun h =>
      deny ⟨e,h⟩⟩
  apply reduced s p star _ hit ⟨u⟩ good c k
  · intro x y n t e f
    apply Classical.byContradiction
    intro neq
    have r : y ≠ s.t x := by
      intro g
      have z := (essential x n).1
      rw [g] at e
      rw [e] at z
      exact k _ z
    apply (essential x n).2
    rw [e,f]
    exact unpair_keep t (Ne.symm neq) r
  intro a b
  refine ⟨sub _ _,?_⟩
  rintro ⟨x,n,rfl,rfl⟩
  exact (essential x n).1
termination_by s.mass
decreasing_by have := s.unpair_mass n; omega

theorem restrict_spanning (d : Drawing H) (b : both G) (k : clean G) (c : linked G)
    (sub : ∀ x y, G x y → H x y) (keep : ∀ x, endAt H x → endAt G x) :
    Nonempty (Drawing G) :=
  simplify b k c d.dart d.s d.p d.spot (fun x => keep _ (d.present x))
    (fun x y a => (d.joins x y).mp (sub _ _ a)) d.flat

end Reach.Wagner
