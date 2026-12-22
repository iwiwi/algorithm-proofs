module
public import Reach.VertexSeparation

@[expose] public section

/-! The prime alternative is a simple rigid graph with at least four vertices. -/
namespace Reach.Sep
open Wagner
variable {V E : Type} {p : E → PredV V} {J A B C D : PredV E} {x y : V} {e : E} {k : Nat}

open Rigidity
theorem four_points {G : Rel V} {x y z w : V} (a : endAt G x) (b : endAt G y)
    (c : endAt G z) (d : endAt G w) (xy : x ≠ y) (xz : x ≠ z) (xw : x ≠ w)
    (yz : y ≠ z) (yw : y ≠ w) (zw : z ≠ w) : ample G := by
  intro i j k
  by_cases h : x ≠ i ∧ x ≠ j ∧ x ≠ k
  · exact ⟨x,a,h⟩
  by_cases l : y ≠ i ∧ y ≠ j ∧ y ≠ k
  · exact ⟨y,b,l⟩
  by_cases m : z ≠ i ∧ z ≠ j ∧ z ≠ k
  · exact ⟨z,c,m⟩
  exact ⟨w,d,by grind⟩

variable [Listed E] [Listed V] (r : joined p J 2) (t : bounded p J 2)
    (i : irreducible p J 2) (n : ¬parallel p J)

include r t i n
theorem enough (s : ¬serial p J) : ample (span p J) := by
  obtain ⟨x,m,l⟩ : ∃ x, touch p J x ∧ ¬pairAt p J x := by
    apply Classical.byContradiction
    intro u; exact s (fun _ h => Classical.byContradiction (fun q => u ⟨_,h,q⟩))
  obtain ⟨e,a,b⟩ := m
  have v := plenty_of n
  obtain ⟨f,c,d,q⟩ := another r t v a b
  have h : localEdges p J x ≠ two e f := by
    intro eq; exact l ((congrArg size eq).trans (double_size q.symm))
  have u : two e f ⊑ localEdges p J x := two_sub ⟨a,b⟩ ⟨c,d⟩
  obtain ⟨g,⟨j,k⟩,o⟩ := u.diff (Ne.symm h)
  have real := rank_pairs r t v
  obtain ⟨y,yx,ey⟩ := pair_at real a b
  obtain ⟨z,zx,fz⟩ := pair_at real c d
  obtain ⟨w,wx,gw⟩ := pair_at real j k
  have ylive : touch p J y := ⟨_,a,by rw [ey]; exact .inr rfl⟩
  have zlive : touch p J z := ⟨_,c,by rw [fz]; exact .inr rfl⟩
  have wlive : touch p J w := ⟨_,j,by rw [gw]; exact .inr rfl⟩
  refine four_points (touch_live real ⟨_,a,b⟩) (touch_live real ylive) (touch_live real zlive)
    (touch_live real wlive) yx zx wx ?_ ?_ ?_
  · intro e; subst z; exact q (no_parallel r t i n c a (fz.trans ey.symm))
  · intro e; subst w; exact o (.inl (no_parallel r t i n j a (gw.trans ey.symm)))
  intro e; subst w; exact o (.inr (no_parallel r t i n j c (gw.trans fz.symm)))

theorem firm (s : ¬serial p J) : Firm (span p J) :=
  ⟨span_both p J,span_clean p J,no_separation r t (plenty_of n)
    (fun q => s (in_series r t i n q)),enough r t i n s⟩

omit n in
theorem skeleton :
    parallel p J ∨ serial p J ∨ (Firm (span p J) ∧
      ∀ e f, J e → J f → p e = p f → e = f) := by
  apply Classical.or_iff_not_imp_left.mpr; intro h
  apply Classical.or_iff_not_imp_left.mpr; intro g
  exact ⟨firm r t i h g,fun _ _ => no_parallel r t i h⟩

end Reach.Sep
