module

public import Diameter.Rotation.QCircuit

@[expose] public section

/- Adapted from the rotation-system library in
   Breaking the Two-Thirds Barrier for Online Dynamic Planar Distances
   (Apache License 2.0). Modified for Lean 4.37 and the module system.
   See NOTICE and LICENSE. -/

/-! Finite inverse by an array scatter. The proofs use enumeration
    only, so they also apply to non-numerical identifiers. -/
namespace Planar.QCircuit
open Planar.Target

variable {A B : Type} {n : Nat}

theorem le_subset {xs ys : List A} (u : xs.Nodup) (h : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  classical
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    obtain ⟨no,unique⟩ := List.nodup_cons.mp u
    have seen := h (List.mem_cons_self ..)
    have sub : xs ⊆ ys.erase a := by
      intro b hb
      have ne : b ≠ a := fun eq => no (eq ▸ hb)
      exact (List.mem_erase_of_ne ne).mpr (h (List.mem_cons_of_mem _ hb))
    have t := ih unique sub
    have pos := List.length_pos_of_mem seen
    rw [List.length_erase_of_mem seen] at t
    rw [List.length_cons]
    omega

theorem map_nodup {xs : List A} {f : A → B} (u : xs.Nodup)
    (one : ∀ x y, f x = f y → x = y) : (xs.map f).Nodup := by
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp (fun {x y} ne eq => ne (one _ _ eq)) u

theorem onto_of_one (I : Index A n) (f : A → A) (one : ∀ x y, f x = f y → x = y)
    (x : A) : ∃ y, f y = x := by
  apply Classical.byContradiction
  intro no
  have u : (x :: I.list.map f).Nodup := by
    apply List.nodup_cons.mpr
    exact ⟨fun h => by obtain ⟨y,_,e⟩ := List.mem_map.mp h; exact no ⟨_,e⟩,
      map_nodup I.unique one⟩
  have h := le_subset (ys:=I.list) u (fun {_} _ => I.all _)
  simp at h
  omega

structure Inverse (f g : A → A) : Prop where
  left : ∀ x, g (f x) = x
  right : ∀ x, f (g x) = x

namespace Inverse

variable {f g : A → A}

theorem one (h : Inverse f g) (x y : A) (eq : f x = f y) : x = y := by
  rw [←h.left x,←h.left y,eq]

theorem symm (h : Inverse f g) : Inverse g f := ⟨h.right,h.left⟩

theorem of_right (I : Index A n) (ok : ∀ x, f (g x) = x) : Inverse f g := by
  have one : ∀ x y, g x = g y → x = y := by
    intro x y e
    rw [←ok x,←ok y,e]
  refine ⟨fun x => ?_,ok⟩
  obtain ⟨y,rfl⟩ := onto_of_one I g one x
  rw [ok]

theorem along (h : Inverse f g) {x y : A} (p : Along f x y) : Along g y x := by
  induction p with
  | refl => exact .refl
  | @more y _ ih =>
    have a := Along.single g (f y)
    rw [h.left] at a
    exact a.trans ih

theorem reverse (h : Inverse f g) {a : A → B} (ok : Orbits f a) : Orbits g a := by
  refine ⟨ok.full,?_⟩
  intro x y
  exact ⟨fun e => h.along ((ok.iff y x).mp e.symm),
    fun p => ((ok.iff y x).mpr (h.symm.along p)).symm⟩

end Inverse

def scatter [DecidableEq A] (f : A → A) (xs : List A) (acc : A → A) :=
  xs.foldl (fun u x => fun i => if i = f x then x else u i) acc

variable [DecidableEq A]

theorem scatter_ok (f : A → A) (xs : List A) (acc : A → A) (y : A)
    (hit : f (acc y) = y ∨ ∃ x ∈ xs, f x = y) : f (scatter f xs acc y) = y := by
  induction xs generalizing acc with
  | nil =>
    simp only [List.not_mem_nil,false_and,exists_false,or_false] at hit
    exact hit
  | cons x xs ih =>
    unfold scatter
    rw [List.foldl_cons]
    apply ih
    by_cases eq : y = f x
    · exact .inl (by rw [ite_eq_left eq]; exact eq.symm)
    rw [ite_eq_right eq]
    refine hit.imp_right ?_
    rintro ⟨a,ha,h⟩
    rcases List.mem_cons.mp ha with rfl|m
    · exact False.elim (eq h.symm)
    · exact ⟨_,m,h⟩

def Index.pre (I : Index A n) (f : A → A) := scatter f I.list id

theorem Index.pre_ok (I : Index A n) {f : A → A} {a : A → B} (ok : Orbits f a) :
    Inverse f (I.pre f) := by
  apply Inverse.of_right I
  intro x
  obtain ⟨y,eq⟩ := ok.onto x
  exact scatter_ok f _ _ _ (.inr ⟨y,I.all _,eq⟩)

end Planar.QCircuit
