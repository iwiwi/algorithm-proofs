module
public import Reach.Uncross

@[expose] public section

/-! In a crossing all common boundary vertices occur in every corner. -/
namespace Reach.Sep
open Wagner
variable {V E : Type} {p : E → PredV V} {J A B C D : PredV E} {x y : V} {e : E} {k : Nat}

theorem meet_rim (t : touch p (A ⋒ B) x) (u : rim p J A x) : rim p J (A ⋒ B) x :=
  ⟨t,touch_sub (A:=J ⊟ A) (fun _ a => ⟨a.1,fun h => a.2 h.1⟩) _ u.2⟩

theorem split_touch (u : A ⊑ J) (t : touch p J x) : touch p A x ∨ touch p (J ⊟ A) x := by
  have m := congrArg (touch p) u.cover
  rw [touch_join] at m
  rwa [←m] at t

theorem meet_rim' (t : touch p (A ⋒ B) x) (u : rim p J B x) : rim p J (A ⋒ B) x :=
  ⟨t,touch_sub (A:=J ⊟ B) (fun _ a => ⟨a.1,fun h => a.2 h.2⟩) _ u.2⟩

theorem rim_split (u : A ⊑ J) (t : rim p J B x) : touch p A x ∨ touch p (J ⊟ A) x :=
  split_touch u (touch_sub (drop _ _) x t.2)

variable [Listed V] (r : joined p J k) (a : Tight p J k A) (b : Tight p J k B)
    (cross : Cross J A B)
include r a b cross

theorem enclosed (q : rim p J A ⊑ touch p B) :
    rim p J (A ⋒ B) = rim p J A := by
  obtain ⟨l,_,m⟩ := uncross r a b cross
  have h : rim p J A ⊑ rim p J (A ⋒ B) :=
    fun x v => meet_rim (m x ⟨v.1,q _ v⟩) v
  symm
  apply h.equal
  exact Nat.le_of_eq ((l.exact r).trans (a.exact r).symm)

theorem all_inside (q : rim p J A ⊑ touch p B) : rim p J B = rim p J A := by
  have z := enclosed r a b cross q
  have w := enclosed r a.rev b (cross.sym.flip b.le a.le).sym (by rw [rim_rev a.le]; exact q)
  rw [rim_rev a.le] at w
  have h : rim p J B ⊑ rim p J A := by
    intro x t
    rcases rim_split a.le t with l|l
    · rw [←z]
      exact meet_rim' ((uncross r a b cross).2.2 x ⟨l,t.1⟩) t
    rw [←w]
    exact meet_rim' ((uncross r a.rev b (cross.sym.flip b.le a.le).sym).2.2 x ⟨l,t.1⟩) t
  exact h.equal (Nat.le_of_eq ((a.exact r).trans (b.exact r).symm))

theorem find_outer (q : rim p J A ≠ rim p J B) :
    ∃ x, rim p J A x ∧ ¬ touch p B x := by
  apply Classical.byContradiction
  intro n
  exact q (all_inside r a b cross (fun _ v =>
    Classical.byContradiction fun d => n ⟨_,v,d⟩)).symm

end Reach.Sep
