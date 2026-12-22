module
public import Planar.RColumn

@[expose] public section

namespace Planar.RTrace
open Planar.QCircuit Planar.QCircuit.Layout Planar.QPiece Planar.Credit
open scoped Classical

variable {p : Piece} {pad cap fee : Nat} {w : p.D → Nat} {c : p.A.Code pad cap}
    {a b v x y : p.V} {S : p.V → Prop} {C : Division p} {T : C.Arc S → Nat}

theorem has_arm (h : C.Encoded c S fee w T) (bd : Bounded p fee w)
    (s : C.visible S a) (u : C.visible S y) (ne : a ≠ y) :
    ∃ e, Arm C S (snap c w).dist T a y e := by
  have t := h.correct bd s u
  obtain ⟨e,r,f,j,q,g⟩ := end_arc t.1 ne
  have b : (snap c w).dist a ((C.union S).tail e) ≤ j := (h.correct bd s Arm.source).2 j q
  have d : Walk (C.union S) T ((C.union S).tail e) ((C.union S).head e) (T e) :=
    by simpa only [Nat.add_zero] using Walk.cons (G:=C.union S) (w:=T) e (.nil _)
  rw [r] at d
  have l := t.2 _ ((h.correct bd s Arm.source).1.append d)
  refine ⟨e,r,f,Nat.le_antisymm l ?_⟩
  exact Nat.le_trans (Nat.add_le_add_right b _) g

end Planar.RTrace
