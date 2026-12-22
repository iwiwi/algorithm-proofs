module
public import Reach.LaceWalk

@[expose] public section

/-! Moving around any vertex inside an ancestor bag locus. -/
namespace Reach.Paths
open Wagner _root_.Reach.Sep Flux Tape
variable {V X E : Type} {G T : Rel V} {r : V} {d : V → Nat} {x y z : X}

variable (c : Drawing G)

variable {c} {a : V} {i j : c.X} (s : Span G T r d)
include s

def up (c : Drawing G) (T : Rel V) (i : c.X) := T (c.p (c.s.t i)) (c.p i)

theorem up_unique (u : up c T i) (v : up c T j) (h : c.p i = c.p j) : i = j := by
  unfold up at *
  exact c.simple _ _ h (s.tree.unique _ _ _ u (h.symm ▸ v))

theorem turn_below {i : c.X} (h : Path T a (c.p i)) (n : ¬up c T i) :
    Path (walk c T a) i (c.s.r i) := by
  by_cases t : descending c T i
  · have l := h.step t
    refine (cross_corner l).trans (Path.trans ?_ (spin_corner h))
    apply skip_self c.s.perm (c.s.t i) (Path (walk c T a) (c.s.r (c.s.t i))) .nil
    intro z q e p
    have k := (c.spot _ _).mp q
    have v : up c T (c.s.t i) := by unfold up; rw [c.s.inv]; exact t
    exact p.trans (turn_below (i:=z) (k ▸ l) (fun f => e (up_unique s f v k.symm)))
  apply free_turn h
  rintro (b|b)
  · exact t b
  unfold descending at b
  rw [c.s.inv] at b
  exact n b
termination_by size (fun j : c.X => d (c.p i) < d (c.p j))
decreasing_by
  have lt := s.tree.strict _ _ t
  have lt' := Nat.lt_of_lt_of_eq lt (congrArg d k)
  exact size_lt (fun _ u => Nat.lt_trans lt' u) ⟨z,lt',Nat.lt_irrefl _⟩

theorem turn_at (h : Path T a (c.p i)) : Path (walk c T a) i (c.s.r i) := by
  by_cases n : up c T i
  · apply retrace
    apply skip_self c.s.perm i (Path (walk c T a) (c.s.r i)) .nil
    intro z q e p
    have k := (c.spot _ _).mp q
    exact p.trans (turn_below s (k ▸ h) (fun f => e (up_unique s f n k.symm)))
  exact turn_below s h n

theorem star_walk (h : Path T a (c.p i)) (t : c.p i = c.p j) :
    Path (walk c T a) i j := by
  apply around ((c.spot _ _).mpr t) (Path (walk c T a) i) .nil
  intro z v p
  exact p.trans (turn_at s ((c.spot _ _).mp v ▸ h))

theorem mate_walk (h : Path T a (c.p i)) : Path (walk c T a) i (c.s.t i) :=
  (turn_at s h).trans (retrace (spin_corner h))

end Reach.Paths
