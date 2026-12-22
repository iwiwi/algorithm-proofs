module
public import Reach.ChildSides

@[expose] public section

/-! At a node, the exterior and its nested children make an unrooted partition. -/
namespace Reach.Sep
open Wagner
variable {V E : Type} {p : E → PredV V} {J A B C D : PredV E} {x y : V} {e : E} {k : Nat}

def hub (p : E → PredV V) (J : PredV E) (k : Nat) (A : PredV E) :=
  atom (J ⊟ A) ⋓ Child p J k A

variable (a : strongSide p J k A)
include a

theorem hub_closed (h : hub p J k A B) : strongSide p J k B := by
  rcases h with i|i
  · rw [show B=J ⊟ A from i]; exact a.rev
  exact i.solid

omit a in
theorem hub_hit (h : hub p J k A B) (b : B e) (m : A e) : Child p J k A B := by
  rcases h with i|i
  · have t : (J ⊟ A) e := (show B=J ⊟ A from i) ▸ b
    exact (t.2 m).elim
  exact i

omit a in
theorem hub_out (h : hub p J k A B) (b : B e) (m : ¬A e) : B = J ⊟ A :=
  h.resolve_right (fun t => m (t.inside _ b))

variable [Listed E] [Listed V] (t : bounded p J k) (w : ¬solo A)
include t w

theorem hub_parts : StrongParts p J k (hub p J k A) := by
  refine ⟨⟨fun _ h => (hub_closed a h).1.le,fun _ h => (hub_closed a h).1.inside,?_,?_⟩,
    fun _ => hub_closed a⟩
  · intro e m
    by_cases z : A e
    · obtain ⟨B,h,b⟩ := child_at a t w z
      exact ⟨B,.inr h,b⟩
    exact ⟨J ⊟ A,.inl rfl,m,z⟩
  intro B C e b c u v
  by_cases z : A e
  · exact (hub_hit b u z).same (hub_hit c v z) a.1.outside u v
  exact (hub_out b u z).trans (hub_out c v z).symm

omit a t w [Listed E] [Listed V] in
theorem branch_below {L : PredV (PredV E)} (m : L ⊑ hub p J k A)
    (o : ¬ L (J ⊟ A)) : expand L ⊑ A := by
  rintro e ⟨B,h,u⟩
  exact Classical.byContradiction fun v => o ((hub_out (m _ h) u v) ▸ h)

theorem branch_strict {L : PredV (PredV E)} (m : L ⊑ hub p J k A)
    (o : ¬ L (J ⊟ A)) (v : ¬solo (hub p J k A ⊟ L)) :
    expand L ⊏ A := by
  refine ⟨branch_below m o,?_⟩
  intro eq
  have q := hub_parts a t w
  apply v
  refine ⟨J ⊟ A,sub.anti ?_ (atom_sub ⟨.inl rfl,o⟩)⟩
  rintro B ⟨h,n⟩
  rcases h with b|b
  · exact b
  have j := q.recover m
  rw [eq] at j
  exact (n (j ▸ (show project (hub p J k A) A B from ⟨.inr b,b.inside⟩))).elim

end Reach.Sep
