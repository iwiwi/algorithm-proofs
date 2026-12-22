module
public import Reach.PlanarBlocks

@[expose] public section

/-! A spanning forest of the selected minor lifts to connections before contraction. Its complementary labels are independent in the new dual. -/
namespace Reach.Planarity
open Flux
variable {V F E I : Type} {p : Ends V E} {d : Ends F E} {q : Ends I E}
  {L A B C : List E} {U : List V} {W : List F} {X : List I}
  {e a b : E} {x y : V} {i j : I} {r : Nat}

variable [DecidableEq I] [DecidableEq E] {f : V → I} {M : I → PredV V}
namespace Blocks
variable (h : Blocks p L A f M)
include h

theorem path (s : A.Perm (B++C)) (w : Path (whole (relabel p f) B) i j)
    (u : M i x) (v : M j y) :
    Path (whole p ((retain p f L A).filter fun z => decide (z ∉ C))) x y := by
  have sub : C ⊆ A := fun _ m => s.symm.subset (List.mem_append_right _ m)
  have nd := (List.nodup_append.mp (s.nodup_iff.mp h.unique)).2.2
  induction w generalizing y with
  | nil => exact h.interior u v sub
  | @step l j _ k ih =>
    obtain ⟨e,m,t⟩ := k
    have a := s.symm.subset (List.mem_append_left _ m)
    have p0 : e ∈ (retain p f L A).filter (fun z => decide (z ∉ C)) :=
      List.mem_filter.mpr ⟨h.kept a,decide_eq_true (fun r => nd _ m _ r rfl)⟩
    obtain ⟨b,c⟩ := h.belongs e a
    rcases t with eq|eq
    · have i : f (p e).1 = l := congrArg Prod.fst eq
      have j' : f (p e).2 = j := congrArg Prod.snd eq
      exact ((ih (i ▸ b)).step ⟨e,p0,.inl rfl⟩).trans (h.interior (j' ▸ c) v sub)
    have j' : f (p e).1 = j := congrArg Prod.fst eq
    have i : f (p e).2 = l := congrArg Prod.snd eq
    exact ((ih (i ▸ c)).step ⟨e,p0,.inr rfl⟩).trans (h.interior (j' ▸ b) v sub)

variable [DecidableEq V] [DecidableEq F]

theorem cotree (t : Plane p d (retain p f L A))
    (s : A.Perm (B++C)) (w : Spans (relabel p f) B A) (v : Universe W) :
    ∃ D, Forest d D ∧ D.Perm C := by
  obtain ⟨R,o,sub,r⟩ := any_forest d C v
  have back : C ⊆ names R := by
    intro e m
    apply Classical.byContradiction
    intro q
    have a := s.symm.subset (List.mem_append_right _ m)
    obtain ⟨l,g⟩ := h.belongs e a
    have d0 := h.path s (w e a) l g
    apply redundant (K:=fun z => z ∈ names R) t (h.kept a) d0 List.filter_sublist.subset
      (by simp [m])
    · intro z k
      exact ⟨h.kept (s.symm.subset (List.mem_append_right _ (sub k))),
        fun x => q (x ▸ k),by simp [sub k]⟩
    exact r e m
  have q := (List.nodup_append.mp (s.nodup_iff.mp h.unique)).2.1
  have len := Nat.le_antisymm (Same.smaller (nodup o) sub) (Same.smaller q back)
  have e := exact_list (nodup o) sub len
  exact ⟨names R,⟨R,o,rfl⟩,e.symm⟩
end Blocks

end Reach.Planarity
