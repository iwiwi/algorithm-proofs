module

public import Diameter.Rotation.QHoles

@[expose] public section

/- Adapted from the rotation-system library in
   Breaking the Two-Thirds Barrier for Online Dynamic Planar Distances
   (Apache License 2.0). Modified for Lean 4.37 and the module system.
   See NOTICE and LICENSE. -/

namespace Planar.QCircuit.Index
open Planar.Credit
open scoped Classical

variable {V U : Type} {n m : Nat} (I : Index V n) (J : Index U m)

theorem everything : I.count (fun _ => True) = n := by
  rw [count,I.all_mass,weight,total_const,Nat.one_mul,I.length]

theorem opposite (P : V → Prop) : I.count P + I.count (Layout.Neg P) = n := by
  have t := I.split_mass (fun _ => 1) P
  rw [weight,total_const,Nat.one_mul,I.length] at t
  exact t

theorem equal_count (K : Index V m) (P : V → Prop) : I.count P = K.count P :=
  (I.subtype _).equal (K.subtype _)

theorem split (P : V → Prop) (π : V → U) (Q : U → Prop) :
    I.count (fun x => P x ∧ Q (π x)) +
    I.count (fun x => P x ∧ Layout.Neg Q (π x)) = I.count P := by
  unfold count mass
  rw [←total_add]
  apply total_congr
  intro x _
  by_cases h : Q (π x) <;> simp [h,Layout.Neg]

noncomputable def push (P : V → Prop) (π : V → U) (u : U) :=
  I.count (fun x => P x ∧ π x = u)

theorem push_mass (P : V → Prop) (π : V → U) (Q : U → Prop) :
    J.mass (I.push P π) Q = I.count (fun x => P x ∧ Q (π x)) := by
  let w u x := if (P x ∧ π x = u) ∧ Q u then 1 else 0
  have one : J.mass (I.push P π) Q = total (fun u => total (w u) I.list) J.list := by
    apply total_congr
    intro u _
    by_cases e : Q u
    · simp only [e,↓reduceIte,w,push,count,mass,and_true]
    · simp [e,w,total_const]
  rw [one,total_swap]
  apply total_congr
  intro x _
  by_cases p : P x ∧ Q (π x)
  · have sel := J.single (π x)
    rw [ite_eq_left p,←sel]
    apply total_congr
    intro u _
    by_cases eq : u = π x
    · simp [w,eq,p.1,p.2]
    · simp [w,eq,Ne.symm eq]
  · rw [ite_eq_right p]
    apply total_zero
    intro u _
    exact ite_eq_right (fun g => p ⟨g.1.1,Eq.mpr (congrArg Q g.1.2) g.2⟩)

theorem push_weight (P : V → Prop) (π : V → U) :
    J.weight (I.push P π) = I.count P := by
  rw [←J.all_mass,I.push_mass]
  simp

theorem image_bound {P : V → Prop} {Q : U → Prop} (f : V → U)
    (hit : ∀ x, P x → Q (f x)) (one : ∀ x y, f x = f y → x = y) :
    I.count P ≤ J.count Q := by
  have bound := le_subset (ys:=J.select Q) (map_nodup (I.distinct P) one) (by
    intro y m
    obtain ⟨x,p,rfl⟩ := List.mem_map.mp m
    exact (J.mem _ _).mpr (hit _ ((I.mem _ _).mp p)))
  rwa [List.length_map,I.len,J.len] at bound

theorem subtype_bound (P : V → Prop) (K : Index {x // P x} m)
    (Q : {x // P x} → Prop) (R : V → Prop) (hit : ∀ x, Q x → R x.val) :
    K.count Q ≤ I.count R := K.image_bound I Subtype.val hit (fun _ _ e => Subtype.ext e)

end Planar.QCircuit.Index
