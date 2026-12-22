module
public import Reach.DartRig

@[expose] public section

/-! The Euler bound and deletion with retained marks, proved by
reversing one pairing at a time. No embedding theorem is used. -/
namespace Reach.Wagner.Rig
open Flux Tape
variable {X : Type} (s : Rig X) {x y a b : X}

theorem pair_walk (u : s.t a = a) (v : s.t b = b) (h : s.group x y) :
    (s.pair u v).group x y := by
  apply h.expand
  rintro z w (e|e)
  · exact .edge (.inl e)
  cases e
  by_cases l : z = a
  · rw [l,u]; exact .nil
  by_cases r : z = b
  · rw [r,v]; exact .nil
  exact .edge (.inr (s.pair_else u v l r))

theorem pair_link (u : s.t a = a) (v : s.t b = b) (z) :
    (s.pair u v).nav z y → s.nav z y ∨ (z = a ∧ y = b) ∨ (z = b ∧ y = a) := by
  rintro (e|e)
  · exact .inl (.inl e)
  by_cases l : z = a
  · rw [l,s.pair_a u v] at e; exact .inr (.inl ⟨l,e.symm⟩)
  by_cases r : z = b
  · rw [r,s.pair_b u v] at e; exact .inr (.inr ⟨r,e.symm⟩)
  rw [s.pair_else u v l r] at e
  exact .inl (.inr e)

variable [Listed X]
theorem pair_group (u : s.t a = a) (v : s.t b = b) :
    (s.pair u v).group x y ↔ s.group x y ∨ (s.group x a ∧ s.group y b) ∨
      (s.group x b ∧ s.group y a) := by
  constructor
  · intro p
    induction p with
    | nil => exact .inl .nil
    | @step z w _ edge ih =>
      rcases s.pair_link u v z edge with e|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · have rev := s.back (.edge e)
        exact ih.imp (fun t => t.step e) (Or.imp
          (fun w => ⟨w.1,rev.trans w.2⟩) (fun w => ⟨w.1,rev.trans w.2⟩))
      · rcases ih with t|⟨k,_⟩|⟨k,_⟩
        · exact .inr (.inl ⟨t,.nil⟩)
        · exact .inr (.inl ⟨k,.nil⟩)
        · exact .inl k
      · rcases ih with t|⟨k,_⟩|⟨k,_⟩
        · exact .inr (.inr ⟨t,.nil⟩)
        · exact .inl k
        · exact .inr (.inr ⟨k,.nil⟩)
  rintro (t|⟨l,r⟩|⟨l,r⟩)
  · exact s.pair_walk u v t
  · exact ((s.pair_walk u v l).step (.inr (s.pair_a u v))).trans (s.pair_walk u v (s.back r))
  exact ((s.pair_walk u v l).step (.inr (s.pair_b u v))).trans (s.pair_walk u v (s.back r))

theorem attached (u : s.t a = a) (v : s.t b = b) (h : s.group a b) :
    (s.pair u v).components = s.components := by
  apply parts_eq
  intro x y
  rw [same,same,pair_group]
  refine ⟨?_,Or.inl⟩
  rintro (p|⟨l,r⟩|⟨l,r⟩)
  · exact p
  · exact (l.trans h).trans (s.back r)
  exact (l.trans (s.back h)).trans (s.back r)

theorem bridge (u : s.t a = a) (v : s.t b = b) (h : ¬s.group a b) :
    (s.pair u v).components + 1 = s.components ∧
    (s.pair u v).score + 2 = s.score := by
  constructor
  · apply merge_count (a:=a) (b:=b) (fun e => h (s.same.mp e))
    intro x y; simp only [same,pair_group]
  have diff : ¬Orbit s.face (s.r a) (s.r b) := fun e =>
    h (((s.walk_r _).trans (s.walk_rim e)).trans (s.back (s.walk_r _)))
  have count : cycles (s.pair u v).face + 1 = cycles s.face := by
    rw [s.pair_face u v]
    exact join_count s.face_inj diff
  rw [score,score,show (s.pair u v).r = s.r from rfl]; omega

def planar := s.mass + 4*s.components ≤ s.score

theorem face_bound (u : s.t a = a) (v : s.t b = b) :
    (s.pair u v).score ≤ s.score+2 := by
  have h : cycles (s.pair u v).face ≤ cycles s.face + 1 := by
    rw [s.pair_face u v]
    exact after_turn s.face_inj _ _
  rw [score,score,show (s.pair u v).r = s.r from rfl]
  omega

theorem lower_step (u : s.t a = a) (v : s.t b = b) (ne : a ≠ b)
    (z : s.score ≤ s.mass + 4*s.components) :
    (s.pair u v).score ≤ (s.pair u v).mass + 4*(s.pair u v).components := by
  rw [s.pair_mass u v ne]
  by_cases h : s.group a b
  · rw [s.attached u v h]
    have := s.face_bound u v
    omega
  obtain ⟨p,q⟩ := s.bridge u v h
  omega

theorem erase_step (u : s.t a = a) (v : s.t b = b) (ne : a ≠ b)
    (z : (s.pair u v).planar) : s.planar := by
  unfold planar at *
  rw [s.pair_mass u v ne] at z
  by_cases h : s.group a b
  · rw [s.attached u v h] at z
    have := s.face_bound u v
    omega
  obtain ⟨p,q⟩ := s.bridge u v h
  omega

omit [Listed X] in
noncomputable def unpair (a : X) : Rig X :=
  ⟨s.r,turn s.t a (s.t a),s.perm,fun x => by
    by_cases l : x = a
    · rw [l,turn,turn,trade_right,trade_right]
    by_cases r : x = s.t a
    · rw [r,turn,turn,s.inv,trade_left,s.inv,trade_left]
    have xl : s.t x ≠ a := fun e => r ((s.inv x).symm.trans (congrArg _ e))
    have xr : s.t x ≠ s.t a := fun e => l (s.mate e)
    rw [turn,turn,trade_else xl xr,s.inv,trade_else l r]⟩

omit [Listed X] in
theorem unpair_l (a : X) : (s.unpair a).t a = a := trade_right _ _

omit [Listed X] in
theorem unpair_r (a : X) : (s.unpair a).t (s.t a) = s.t a := by
  change trade a (s.t a) (s.t (s.t a)) = s.t a
  rw [s.inv,trade_left]

omit [Listed X] in
theorem unpair_other (h : x ≠ a) (k : x ≠ s.t a) :
    (s.unpair a).t x = s.t x :=
  trade_else (fun e => k ((s.inv x).symm.trans (congrArg _ e))) (fun e => h (s.mate e))

omit [Listed X] in
theorem recover (a : X) :
    (s.unpair a).pair (s.unpair_l a) (s.unpair_r a) = s := by
  cases s
  simp only [pair,unpair,turn_twice]

theorem unpair_mass (n : s.t a ≠ a) : (s.unpair a).mass + 2 = s.mass := by
  have m := (s.unpair a).pair_mass (s.unpair_l a) (s.unpair_r a) n.symm
  rw [s.recover] at m
  exact m.symm

theorem euler_le (s : Rig X) : s.score ≤ s.mass + 4*s.components := by
  by_cases h : ∀ x, s.t x = x
  · rw [s.no_edges h]; omega
  obtain ⟨x,n⟩ := Classical.not_forall.mp h
  have k := (s.unpair x).lower_step (s.unpair_l x) (s.unpair_r x) (Ne.symm n)
    (euler_le (s.unpair x))
  rw [s.recover] at k
  exact k
termination_by s.mass
decreasing_by have := s.unpair_mass n; omega

theorem unpair_planar (n : s.t a ≠ a) (h : s.planar) : (s.unpair a).planar := by
  apply (s.unpair a).erase_step (s.unpair_l a) (s.unpair_r a) n.symm
  rw [s.recover]; exact h

theorem solid_euler (c : s.solid) (u : X) : s.score ≤ s.mass+4 := by
  have h := s.euler_le
  rw [s.components_one c u] at h
  exact h

theorem planar_flat (h : s.planar) (u : X) : s.flat := by
  obtain ⟨l,z,k⟩ := representatives s.group
  obtain ⟨x,m,_⟩ := k u
  have pos : 0 < s.components := by
    rw [components,parts_by_list z k]; exact List.length_pos_of_mem m
  unfold planar at h
  unfold flat; omega

theorem flat_planar (h : s.flat) (c : s.solid) (u : X) : s.planar := by
  rw [planar,s.components_one c u]
  exact h

end Reach.Wagner.Rig
