module
public import Reach.RayConjugate

@[expose] public section

/-! A face cut on one map is a coboundary on the dual of every other map. -/
namespace Reach.Rigidity
open Wagner Flux Tape Model
variable {n : Nat} {G : Graph n}

variable (d w : Drawing G)

theorem transport_cut (B : (d.X → Prop) → Bool) :
    ∃ c : w.X → Bool, (∀ x y, same w x y → c x = c y) ∧
      ∀ z, (B (d.region z) ^^ B (d.region (d.s.t z))) =
        (c (send d w z) ^^ c (send d w (d.s.t z))) := by
  classical
  obtain ⟨x⟩ := w.dart
  letI : Nonempty (Labels w.p) := ⟨label _ x⟩
  letI : Nonempty (Labels w.region) := ⟨label _ x⟩
  obtain ⟨r,o⟩ := w.rotations
  obtain ⟨s,k⟩ := exchange_dual d w
  have sphere := o.sphere (listing_all _) (listing_all _) (unique _) all w.connected_primal
    w.connected_dual w.euler
  have rot := k.tours (unique _) all ⟨label _ x⟩
  obtain ⟨b,eq⟩ := sphere.dual.plane.zero (rot.switch (B ∘ Labels.val))
  refine ⟨b ∘ label w.region,?_,?_⟩
  · intro x y h
    exact congrArg b (label_inj ((orb_eq w.s.face_inj).mpr h))
  intro z
  obtain ⟨t,p⟩ := w.read_onto (send d w z)
  have e := eq t.1 (all _)
  rw [delta_pair (Tape.ends _ t),delta_pair (Tape.ends _ t), w.endpoint, w.endpoint,
    w.endpoint, w.endpoint, w.read_twin,p,←send_mate] at e
  simp only [Function.comp_apply,label,send_rev] at e
  exact e

structure Transfer (d w : Drawing G) (f : d.X) (h : d.X → Bool) : Prop where
  follows : ∀ x y, same w (send d w x) (send d w y) → h x = h y
  jump : ∀ x, h x ≠ h (d.s.t x) ↔ arc d f x

theorem face_gauge (k : Firm G) (f : d.X) : ∃ h, Transfer d w f h := by
  classical
  obtain ⟨c,l,t⟩ := transport_cut d w (fun R => decide (R = d.region f))
  refine ⟨c ∘ send d w,(fun x y h => l _ _ h),?_⟩
  intro x
  have v : ¬ (same d f x ∧ same d f (d.s.t x)) :=
    fun m => other_side k d x ((same.sym d m.1).chain d m.2)
  have xor (a b : Bool) : a ≠ b ↔ (a ^^ b) = true := by cases a <;> cases b <;> decide
  have right (z : d.X) : d.region z = d.region f ↔ same d f z :=
    eq_comm.trans (orb_eq d.s.face_inj)
  rw [xor,Function.comp_apply, Function.comp_apply,←t x]
  simp only [right,arc]
  by_cases m : same d f x
  · have n : ¬same d f (d.s.t x) := fun a => v ⟨m,a⟩
    simp [m,n]
  simp [m]

end Reach.Rigidity
