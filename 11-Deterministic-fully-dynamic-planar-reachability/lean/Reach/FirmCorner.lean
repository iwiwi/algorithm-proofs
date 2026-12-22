module
public import Reach.RigidFaces

@[expose] public section

/-! Orientation of an incident face detects the sense of each ordered corner. -/
namespace Reach.Rigidity
open Wagner Flux Tape Model
variable {n : Nat} {G : Graph n}

variable (k : Firm G) (d w : Drawing G) {x : d.X} {g : w.X}

def direct (d w : Drawing G) (x : d.X) :=
  w.s.r (send d w x) = send d w (d.s.r x)
def mirror (d w : Drawing G) (x : d.X) :=
  w.s.r (send d w (d.s.r x)) = send d w x

include k

theorem corner_out {f y : d.X} (p : same d f (d.s.r x)) (q : arc d f y)
    (e : d.p y = d.p x) (n : y ≠ x) : y = d.s.r x := by
  rcases (arc_at d _ _).mp q with h|h
  · exact same_vertex k d h p (e.trans (d.spot.next _).symm)
  exact (n (d.s.perm (same_vertex k d h p
    (((d.spot.next _).trans e).trans (d.spot.next _).symm)))).elim

theorem orient (p : arc w g (send d w x)) (q : arc w g (send d w (d.s.r x))) :
    (direct d w x ∧ same w g (w.s.r (send d w x))) ∨
    (mirror d w x ∧ same w g (send d w x)) := by
  have e : w.p (send d w (d.s.r x)) = w.p (send d w x) := by
    rw [send_tail,send_tail,d.spot.next]
  have n : send d w (d.s.r x) ≠ send d w x := fun m => no_one k d x (send_inj d w m)
  rcases (arc_at w _ _).mp p with p|p
  · right
    refine ⟨?_,p⟩
    rcases (arc_at w _ _).mp q with q|q
    · exact (n (same_vertex k w q p e)).elim
    exact same_vertex k w q p ((w.spot.next _).trans e)
  exact .inl ⟨(corner_out k w p q e n).symm,p⟩

theorem choice_at (x : d.X) : direct d w x ∨ mirror d w x := by
  obtain ⟨g,h,_⟩ := facial k d w (d.s.t x)
  have a := (h x).mp (.inr (same.here d _))
  have b := (h _).mp (.inl (twin_next d x))
  exact (orient k d w a b).imp And.left And.left

theorem exclusive (a : direct d w x) (b : mirror d w x) : False :=
  no_two k w _ ((congrArg _ a).trans b)

theorem star_parity (x : d.X) : direct d w x ↔ direct d w (d.s.r x) := by
  constructor
  · intro h
    rcases choice_at k d w (d.s.r x) with i|i
    · exact i
    exact (no_two k d x (send_inj d w (w.s.perm (Eq.trans i (Eq.symm h))))).elim
  intro h
  rcases choice_at k d w x with i|i
  · exact i
  exact (no_two k d x (send_inj d w (Eq.trans (Eq.symm h) i))).elim

end Reach.Rigidity
