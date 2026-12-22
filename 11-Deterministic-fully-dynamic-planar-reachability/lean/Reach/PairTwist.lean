module
public import Reach.PlanarSubmap

@[expose] public section

/-! Swapping the successors of two elements in a cycle. The cuts used below act on the domain of the successor. -/
namespace Reach.Chords
open Wagner Flux Tape
variable {X Y : Type} {a b c d x y z : X} {f g : X → X}
  {s t u : Rig X}

noncomputable def twist (f : X → X) (a b x : X) := f (trade a b x)

theorem twist_inj (p : Inject f) (a b : X) : Inject (twist f a b) :=
  comp_inj p (trade_inj a b)

theorem twist_eq (p : Inject f) (a b : X) : twist f a b = turn f (f a) (f b) := by
  funext x
  by_cases h : x=a
  · rw [h,twist,turn,trade_left,trade_left]
  by_cases k : x=b
  · rw [k,twist,turn,trade_right,trade_right]
  rw [twist,turn,trade_else h k,trade_else (mt p h) (mt p k)]

theorem twin_twist (f : X → X) (a b : X) : twist f a b = twist f b a := by
  unfold twist; rw [trade_sym]

theorem on_pair (p : s.t a = a) (q : s.t b = b) :
    (s.pair p q).face = twist s.face a b := by
  rw [s.pair_face p q,twist_eq s.face_inj]
  rw [show s.face a = s.r a from congrArg s.r p,show s.face b = s.r b from congrArg s.r q]

variable [Listed X]

theorem same_next (p : Inject f) : Orbit f (f a) (f b) ↔ Orbit f a b :=
  ⟨fun t => ((orbit_edge _ _).trans t).trans (orb_rev p (orbit_edge _ _)),
    fun t => ((orb_rev p (orbit_edge _ _)).trans t).trans (orbit_edge _ _)⟩

theorem separates (p : Inject f) (q : Orbit f a b) (h : a ≠ b) :
    ¬Orbit (twist f a b) a b := by
  intro k
  have e := (same_next (twist_inj p a b)).mpr k
  rw [show twist f a b a = f b from congrArg f (trade_left ..),
    show twist f a b b = f a from congrArg f (trade_right ..)] at e
  have d := orb_rev (twist_inj p a b) e
  rw [twist_eq p] at d
  exact split_turn p ((same_next p).mpr q) (mt p h) d

theorem recut (p : Inject f) (q : Orbit f a b) (h : a ≠ b) (k : Orbit f x y) :
    Orbit (twist f a b) x y ∨
      (Orbit (twist f a b) x a ∧ Orbit (twist f a b) y b) ∨
      (Orbit (twist f a b) x b ∧ Orbit (twist f a b) y a) := by
  apply (turn_cases (twist_inj p a b) (separates p q h)).mp
  have e : turn (twist f a b) a b = trade a b ∘ f ∘ trade a b := rfl
  rw [e]
  suffices Orbit f (trade a b x) (trade a b y) by
    have u := orbit_map (k:=trade a b) (u:=trade a b ∘ f ∘ trade a b)
      (by intro z; simp [trade_twice]) this
    simpa [trade_twice] using u
  have t (z : X) : Orbit f z (trade a b z) := by
    by_cases l : z=a
    · rw [l,trade_left]; exact q
    by_cases w : z=b
    · rw [w,trade_right]; exact orb_rev p q
    rw [trade_else l w]; exact .nil
  exact ((orb_rev p (t x)).trans k).trans (t y)

end Reach.Chords
