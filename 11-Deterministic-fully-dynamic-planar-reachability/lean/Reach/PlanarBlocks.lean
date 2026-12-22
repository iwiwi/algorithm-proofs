module
public import Reach.PlanarGirth

@[expose] public section

/-! Represent a minor by one selected edge for each required pair. Retain internal branch edges and the selected edges, then identify the faces of erased edges. -/
namespace Reach.Planarity
open Flux
variable {V F E I : Type} {p : Ends V E} {d : Ends F E} {q : Ends I E}
  {L A B C : List E} {U : List V} {W : List F} {X : List I}
  {e a b : E} {x y : V} {i j : I} {r : Nat}

structure Blocks (p : Ends V E) (L A : List E) (f : V → I) (B : I → PredV V) : Prop where
  labels : ∀ i x, B i x → f x = i
  connected : ∀ i, Wagner.connected (whole p L) (B i)
  belongs : ∀ e ∈ A, B (f (p e).1) (p e).1 ∧ B (f (p e).2) (p e).2
  sub : A ⊆ L
  unique : A.Nodup
  proper : ∀ e ∈ A, f (p e).1 ≠ f (p e).2

variable [DecidableEq I] [DecidableEq E] {f : V → I} {M : I → PredV V}
def keep (p : Ends V E) (f : V → I) (A : List E) (e : E) :=
  decide (f (p e).1 = f (p e).2 ∨ e ∈ A)
def retain (p : Ends V E) (f : V → I) (L A : List E) := L.filter (keep p f A)

namespace Blocks
variable (h : Blocks p L A f M)
include h

theorem kept : A ⊆ retain p f L A :=
  fun _ a => List.mem_filter.mpr ⟨h.sub a,decide_eq_true (.inr a)⟩

theorem closed [DecidableEq V] [DecidableEq F] (t : Plane p d (retain p f L A)) :
    Closed (relabel p f) d A := by
  intro c
  obtain ⟨R,w⟩ := take_labels h.unique h.kept
  have nd := (List.nodup_append.mp (w.nodup_iff.mp t.distinct)).2.2
  have v : balance d R (delta p (c ∘ f)) = zero := by
    apply no_flow
    intro e a
    have m := List.mem_filter.mp (w.symm.subset (List.mem_append_right _ a))
    have b := (of_decide_eq_true m.2).resolve_right (fun l => nd _ l _ a rfl)
    simp only [delta,Function.comp_apply,b,Bool.xor_self]
  have z := t.rotation.switch (c ∘ f)
  rw [reordered w,concat,v,right_zero] at z
  exact z

theorem interior (u : M i x) (v : M i y) (s : C ⊆ A) :
    Path (whole p ((retain p f L A).filter fun z => decide (z ∉ C))) x y := by
  apply ((h.connected i).2 x y u v).expand
  rintro a b ⟨m,n,e,r,w⟩
  have t : f (p e).1 = f (p e).2 := by
    rcases w with r|r <;> simp [r,h.labels _ _ m,h.labels _ _ n]
  have k : e ∈ retain p f L A :=
    List.mem_filter.mpr ⟨r,decide_eq_true (.inl t)⟩
  exact .edge ⟨e,List.mem_filter.mpr ⟨k,decide_eq_true (fun l => h.proper _ (s l) t)⟩,w⟩

end Blocks

end Reach.Planarity
