module
public import Reach.PairCoherence

@[expose] public section

/-! Every paired edge of a forest separates its endpoints. This implies Euler equality for any rotation and one face per component. -/
namespace Reach.Chords
open Wagner Flux Tape
variable {X Y : Type} {a b c d x y z : X} {f g : X → X}
  {s t u : Rig X}

structure Divide (s : Rig X) (x : X) (P : PredV X) : Prop where
  out : P x
  inside : ¬P (s.t x)
  corner : ∀ y, P (s.r y) ↔ P y
  away : ∀ y, y ≠ x → y ≠ s.t x → (P (s.t y) ↔ P y)

def Forest (s : Rig X) := ∀ x, s.t x ≠ x → ∃ P, Divide s x P

variable {P : PredV X}

theorem Divide.apart (h : Divide s x P) : ¬ (s.unpair x).group x (s.t x) := by
  intro p
  apply h.inside
  suffices ∀ y, (s.unpair x).group x y → P y from this _ p
  intro y q
  induction q with
  | nil => exact h.out
  | @step a b _ e ih =>
    rcases e with e|e
    · exact (show s.r a=b from e) ▸ (h.corner a).mpr ih
    rw [←e]
    by_cases d : a=x
    · rw [d,s.unpair_l]; exact h.out
    by_cases k : a=s.t x
    · rw [k,s.unpair_r]; rwa [k] at ih
    rw [s.unpair_other d k]
    exact (h.away _ d k).mpr ih

theorem Forest.sub (h : Forest t) (e : Ext s t) : Forest s := by
  intro x n
  have m := e.keep n
  obtain ⟨P,k⟩ := h x (by rw [m]; exact n)
  refine ⟨P,k.out,by rw [←m]; exact k.inside,fun y => by rw [e.same,k.corner],?_⟩
  intro y r t
  by_cases u : s.t y = y
  · rw [u]
  rw [←e.keep u]
  exact k.away _ r (by rw [m]; exact t)

variable [Listed X]

theorem Forest.planar {s : Rig X} (h : Forest s) : s.planar := by
  by_cases q : ∀ x, s.t x = x
  · have k : s.mass = 0 := by rw [Rig.mass,size_ext (B:=fun _ => False) (by simp [q]),size_empty]
    rw [Rig.planar,k,s.no_edges q]; omega
  obtain ⟨x,n⟩ := Classical.not_forall.mp q
  have b := (h x n).choose_spec.apart
  obtain ⟨d,f⟩ := (s.unpair x).bridge (s.unpair_l x) (s.unpair_r x) b
  rw [s.recover] at d f
  have k := planar (h.sub (unpaired s x))
  have w := s.unpair_mass n
  unfold Rig.planar at k ⊢; omega
termination_by s.mass
decreasing_by have := s.unpair_mass n; omega

theorem Divide.orbit (h : Divide s x P) : Orbit s.face x (s.t x) := by
  apply Classical.byContradiction
  intro k
  have b : ¬P (s.face x) := fun a => h.inside ((h.corner _).mp a)
  have w : ∀ y, Orbit s.face (s.face x) y → ¬P y := by
    intro y p
    induction p with
    | nil => exact b
    | @step y z q r u =>
      rw [←show s.face y=z from r]
      have n : y ≠ x := fun e => u (e.symm ▸ h.out)
      have m : y ≠ s.t x := fun e => k ((orbit_edge _ _).trans (e ▸ q))
      exact fun t => u ((h.away _ n m).mp ((h.corner _).mp t))
  exact w x (orb_rev s.face_inj (orbit_edge _ _)) h.out

theorem Forest.one (h : Forest s) (x y : X) : Orbit s.face x y ↔ s.group x y := by
  refine ⟨s.walk_rim,?_⟩
  have w (z) : Orbit s.face z (s.t z) := by
    by_cases n : s.t z = z
    · rw [n]; exact .nil
    exact (h z n).choose_spec.orbit
  intro p
  apply p.expand
  rintro a b (r|t)
  · exact (w a).step (by rw [Step,Rig.face,Function.comp_apply,s.inv,r])
  rw [←t]; exact w _

end Reach.Chords
