module
public import Reach.PLink

@[expose] public section

/-! At a serial node each pole is used by exactly two arms. Excluding those arms removes every incidence at the pole. -/
namespace Reach.Sep
open Wagner
variable {V E : Type} {p : E → PredV V} {J A B C D : PredV E} {x y : V} {e : E} {k : Nat}

variable {L : PredV (PredV E)} (q : Node p J 2 L)

include q
theorem Node.only_slot (u : L A) (v : A e) (t : p e x) (w : L B) (b : rim p J B x) :
    rim p J A x := by
  by_cases l : A=B
  · rwa [l]
  obtain ⟨f,i,h⟩ := b.1
  exact ⟨⟨_,v,t⟩,f,q.opposite u w (Ne.symm l) _ i,h⟩

theorem Node.pin (a : L A) (w : rim p J A x) :
    ∃ B, L B ∧ B ≠ A ∧ rim p J B x := by
  obtain ⟨e,⟨m,n⟩,v⟩ := w.2
  obtain ⟨B,b,t⟩ := q.cover _ m
  exact ⟨B,b,fun i => n (i ▸ t),q.only_slot b t v a w⟩

variable [Listed E] (r : serial (rim p J) L)
include r

omit q in
theorem series_two (a : L A) (b : L B) (n : A ≠ B) (l : rim p J A x) (u : rim p J B x)
    (c : L C) (t : rim p J C x) : C = A ∨ C = B := by
  apply Classical.or_iff_not_imp_left.mpr; intro m
  apply Classical.byContradiction; intro j
  exact not_two (A:=localEdges (rim p J) L x) (a:=A) (b:=B) (c:=C)
    ⟨a,l⟩ ⟨b,u⟩ ⟨c,t⟩ n m j (r _ ⟨_,a,l⟩)

theorem series_star (a : L A) (b : L B) (n : A ≠ B) (l : rim p J A x) (u : rim p J B x) :
    localEdges p J x ⊑ A ⋓ B := by
  rintro e ⟨j,h⟩
  obtain ⟨C,c,t⟩ := q.cover _ j
  rcases series_two r a b n l u c (q.only_slot c t h a l) with e|e
  · exact .inl (e ▸ t)
  exact .inr (e ▸ t)

theorem series_cross (a : L A) (b : L B) (n : A ≠ B) (l : rim p J A x) (u : rim p J B x)
    {C D : PredV E} (v : B ⊑ D) (w : rim p J (C ⋓ D) x) :
    touch p (A ⊟ C) x := by
  obtain ⟨e,⟨j,h⟩,t⟩ := w.2
  have y := series_star q r a b n l u e ⟨j,t⟩
  exact ⟨e,⟨y.resolve_right (fun i => h (.inr (v _ i))),fun i => h (.inl i)⟩,t⟩

end Reach.Sep
