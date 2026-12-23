module

public import Diameter.Rotation.QDoor

@[expose] public section

/- Adapted from the rotation-system library in
   Breaking the Two-Thirds Barrier for Online Dynamic Planar Distances
   (Apache License 2.0). Modified for Lean 4.37 and the module system.
   See NOTICE and LICENSE. -/

namespace Planar.QCircuit
open Planar.Target Planar.QFace
open scoped Classical

variable {D F : Type} {f : D → D} {a : D → F} {h i j k : Nat}
  {c d e : D}

noncomputable def offset (f : D → D) (c d : D) : Nat :=
  if h : ∃ i, visit f c i = d then
    (least_witness (fun i => visit f c i = d) h.choose_spec).choose else 0

theorem offset_ok (p : Along f c d) :
    visit f c (offset f c d) = d ∧ ∀ i, visit f c i = d → offset f c d ≤ i := by
  have t := index_of p
  rw [offset,dite_eq_left t]
  exact (least_witness (fun i => visit f c i = d) t.choose_spec).choose_spec

theorem offset_start (f : D → D) (c : D) : offset f c c = 0 :=
  Nat.eq_zero_of_le_zero ((offset_ok (show Along f c c from .refl)).2 0 rfl)

theorem offset_small (I : Index D h) (p : Along f c d) : offset f c d < h := by
  obtain ⟨i,t,r⟩ := short I p
  exact Nat.lt_of_le_of_lt ((offset_ok p).2 i r) t

theorem offset_ne {u : D} (p : Along f c u) (lt : i < j) (top : j ≤ offset f c u) :
    visit f c i ≠ visit f c j := by
  intro eq
  have h : visit f c (i + (offset f c u - j)) = u := by
    rw [plus,eq,←plus,Nat.add_sub_of_le top]
    exact (offset_ok p).1
  have e := (offset_ok p).2 _ h
  omega

theorem offset_inj (p : Along f c d) (q : Along f c e)
    (eq : offset f c d = offset f c e) : d = e := by
  rw [←(offset_ok p).1,eq,(offset_ok q).1]

theorem offset_fixed {u : D} (p : Along f c u) (le : i ≤ offset f c u) :
    offset f c (visit f c i) = i := by
  have q := offset_ok (follows f c i)
  exact Nat.le_antisymm (q.2 _ rfl)
    (Nat.le_of_not_gt (fun lt => offset_ne p lt le q.1))

theorem offset_next (I : Index D h) (o : Orbits f a) (p : a c = a d) (ne : f d ≠ c) :
    offset f c (f d) = offset f c d + 1 := by
  have h := offset_ok ((o.iff _ _).mp p)
  have s := offset_ok (Target.Along.more ((o.iff _ _).mp p))
  have le := s.2 (offset f c d + 1) (by rw [visit,h.1])
  have r := s.1
  cases t : offset f c (f d) with
  | zero => rw [t,visit] at r; exact False.elim (ne r.symm)
  | succ k =>
    rw [t,visit] at r
    have v := I.onto_inj o.onto
    have := h.2 _ (v _ _ r)
    omega

theorem between_change {P : Nat → Prop} (lt : i < j) (diff : P i ≠ P j) :
    ∃ t, i ≤ t ∧ t < j ∧ P t ≠ P (t+1) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases d : P i = P j
    · exact ⟨j,by omega,by omega,d ▸ diff⟩
    · have n : i ≠ j := fun e => d (congrArg P e)
      obtain ⟨t,l,r,e⟩ := ih (by omega) d
      exact ⟨t,l,by omega,e⟩

end Planar.QCircuit
