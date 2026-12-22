module
public import Reach.Fusing

@[expose] public section

/-! Each disjoint pair is replaced by the same binary parent at
every vertex of the two children. Unmatched parts promote verbatim. -/
namespace Reach.Pairs
open Flux Decrement
variable {V E : Type} {p : Ends V E} {t m n : PredV E} {d : V → Nat}
    {U : List V} {L : List E} {x y z : V} {e f : E}

open Thirds Tape Boundary Centre
variable [DecidableEq V] {B C D : V → VertexTree V} {a b : Signal V}
  {i j k : Nat}

abbrev selection (p : Ends V E) (L : List E) (B : V → VertexTree V) :=
  Matching (qends p B) (member (live p L B)) (qdeg p L B)

abbrev full (p : Ends V E) (L : List E) (B : V → VertexTree V) :=
  Maximal (qends p B) (member (live p L B)) (qdeg p L B)

def hits (p : Ends V E) (B : V → VertexTree V) (m : PredV E) (x : V) :=
  covered (qends p B) m (rep B x)

def fused (p : Ends V E) (B : V → VertexTree V) (e : E) :=
  pair B (p e).1 (p e).2

noncomputable def contract (p : Ends V E) (B : V → VertexTree V) (m : PredV E) (x : V) :=
  open Classical in
  if h : hits p B m x then fused p B h.choose else B x

theorem alone (g : ¬ hits p B m x) : contract p B m x = B x := by
  rw [contract,dite_eq_right g]

theorem joined (a : selection p L B m) (q : m e) (h : meets (qends p B) e (rep B x)) :
    contract p B m x = fused p B e := by
  have u : hits p B m x := ⟨e,q,h⟩
  rw [contract,dite_eq_left u, a.apart _ _ _ u.choose_spec.1 q u.choose_spec.2 h]

theorem choices (a : selection p L B m) (x : V) :
    (¬ hits p B m x ∧ contract p B m x = B x) ∨
    ∃ e, m e ∧ meets (qends p B) e (rep B x) ∧ contract p B m x = fused p B e := by
  by_cases h : hits p B m x
  · obtain ⟨e,q,h⟩ := h
    exact .inr ⟨e,q,h,joined a q h⟩
  exact .inl ⟨h,alone h⟩

theorem all_hits (s : Parts p L B k) :
    (fused p B e).set x = true ↔ meets (qends p B) e (rep B x) := by
  change sideBySide B (p e).1 (p e).2 x = true ↔ _
  rw [sideBySide,Bool.or_eq_true_iff,s.mark,s.mark]
  exact or_congr eq_comm eq_comm

theorem constant (a : selection p L B m) (g : B x = B y) :
    contract p B m x = contract p B m y := by
  have h : rep B x = rep B y := congrArg pin g
  rcases choices a x with ⟨l,z⟩|⟨e,q,u,z⟩
  · have r : ¬hits p B m y := by unfold hits; rw [← h]; exact l
    rw [z,alone r,g]
  rw [h] at u
  exact z.trans (joined a q u).symm

theorem made (s : Parts p L B k) (a : selection p L B m) :
    Parts p L (contract p B m) (k+1) := by
  constructor
  · intro x
    unfold cell
    rcases choices a x with ⟨_,g⟩|⟨e,_,u,g⟩ <;> rw [g]
    · exact s.inside _
    exact (all_hits s).mpr u
  · intro x y h
    unfold cell at h
    rcases choices a x with ⟨_,g⟩|⟨e,q,u,g⟩ <;> rw [g] at h
    · exact constant a (s.same _ _ h)
    exact (joined a q ((all_hits s).mp h)).trans g.symm
  · intro x
    rcases choices a x with ⟨_,g⟩|⟨e,q,_,g⟩ <;> rw [g]
    · exact s.valid _
    exact pair_valid s (a.good _ q).1 (.inl rfl) (a.good _ q).2
  · intro x
    unfold cell
    rcases choices a x with ⟨_,g⟩|⟨e,q,_,g⟩ <;> rw [g]
    · exact s.conn _
    exact pair_span s (a.good _ q).1 (.inl rfl)
  intro x
  rcases choices a x with ⟨_,g⟩|⟨e,_,_,g⟩ <;> rw [g]
  · exact Nat.le_succ_of_le (s.height _)
  exact Nat.succ_le_succ (Nat.max_le.mpr ⟨(s.height _), (s.height _)⟩)

end Reach.Pairs
