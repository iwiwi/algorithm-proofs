module

public import Diameter.Rotation.QDescend

@[expose] public section

/- Adapted from the rotation-system library in
   Breaking the Two-Thirds Barrier for Online Dynamic Planar Distances
   (Apache License 2.0). Modified for Lean 4.37 and the module system.
   See NOTICE and LICENSE. -/

namespace Planar.QCircuit
open Planar.Target

variable {D V F : Type} {n h f : Nat} {A : Layout V D} {face : D → F}

theorem perm_of_unique {l k : List D} (a : l.Nodup) (b : k.Nodup)
    (e : ∀ x, x ∈ l ↔ x ∈ k) : l.Perm k := by
  classical
  induction l generalizing k with
  | nil =>
    cases k with
    | nil => exact .nil
    | cons x t => exact False.elim (by simpa using (e x).mpr (List.mem_cons_self ..))
  | cons x xs ih =>
    have hit := (e x).mp (List.mem_cons_self ..)
    apply List.Perm.trans _ (List.perm_cons_erase hit).symm
    apply List.Perm.cons
    obtain ⟨ne,u⟩ := List.nodup_cons.mp a
    refine ih u (b.erase x) ?_
    intro y
    rw [b.mem_erase_iff,←e,List.mem_cons]
    by_cases eq : y = x
    · subst y; simp [ne]
    · simp [eq]

theorem Index.rename (I : Index D h) {g : D → D} (one : ∀ x y, g x = g y → x = y) :
    (I.list.map g).Perm I.list := by
  apply perm_of_unique (map_nodup I.unique one) I.unique
  intro x
  obtain ⟨d,eq⟩ := onto_of_one I g one x
  exact ⟨fun _ => I.all _,fun _ => List.mem_map.mpr ⟨d,I.all d,eq⟩⟩

def add (xs : List D) (p : D → Int) : Int :=
  (xs.map p).sum

theorem cons (x : D) (xs : List D) (p : D → Int) :
    add (x::xs) p = p x + add xs p := by simp [add]

theorem add_perm {xs ys : List D} (e : xs.Perm ys) (p : D → Int) :
    add xs p = add ys p := by
  induction e with
  | nil => rfl
  | cons _ _ ih => rw [cons,cons,ih]
  | swap => rw [cons,cons,cons,cons]; omega
  | trans _ _ a b => exact a.trans b

theorem add_rename (I : Index D h) {g : D → D} (one : ∀ x y, g x = g y → x = y)
    (p : D → Int) : add I.list (fun d => p (g d)) = add I.list p := by
  simpa only [add,List.map_map,Function.comp_def] using add_perm (I.rename one) p

theorem add_sub (xs : List D) (p q : D → Int) :
    add xs (fun d => p d - q d) = add xs p - add xs q := by
  induction xs with
  | nil => simp [add]
  | cons x xs ih => simp only [cons,ih]; omega

theorem add_plus (xs : List D) (p q : D → Int) :
    add xs (fun d => p d + q d) = add xs p + add xs q := by
  induction xs with
  | nil => simp [add]
  | cons x xs ih => simp only [cons,ih]; omega

theorem add_zero (xs : List D) (p : D → Int) (z : ∀ d ∈ xs, p d = 0) : add xs p = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [cons,z _ (List.mem_cons_self ..),ih (fun _ m => z _ (List.mem_cons_of_mem _ m))]
    simp

theorem add_two (I : Index D h) (p : D → Int) {x y : D} (ne : x ≠ y)
    (z : ∀ d, d ≠ x → d ≠ y → p d = 0) : add I.list p = p x + p y := by
  classical
  have e := List.perm_cons_erase (I.all x)
  have m := I.unique.mem_erase_iff.mpr ⟨Ne.symm ne,I.all y⟩
  have u := List.perm_cons_erase m
  rw [add_perm e,cons,add_perm u,cons,add_zero,Int.add_zero]
  intro d hd
  obtain ⟨dy,hx⟩ := (I.unique.erase x).mem_erase_iff.mp hd
  exact z d (I.unique.mem_erase_iff.mp hx).1 dy

open scoped Classical
noncomputable def light (P : Prop) : Int := if P then 1 else 0

theorem distinct {P Q : Prop} (ne : P ≠ Q) : light P - light Q ≠ 0 := by
  unfold light
  split <;> split <;> first | decide | exact False.elim (ne (propext (by simp [*])))

namespace Layout

def flux (A : Layout V D) (face : D → F) (p : V → Int) (q : F → Int) (d : D) :=
  (q (face d) - q (face (A.rev d))) * (p (A.vertex d) - p (A.End d))

theorem flux_flip (ok : A.Valid face) (p : V → Int) (q : F → Int) (d : D) :
    A.flux face p q (A.rev d) = A.flux face p q d := by
  unfold flux End
  rw [ok.dual,←Int.neg_sub (q (face d)),←Int.neg_sub (p (A.vertex d)),Int.neg_mul_neg]

theorem cancel (ok : A.Valid face) (I : Index D h) (p : V → Int) (q : F → Int) :
    add I.list (A.flux face p q) = 0 := by
  let t d := q (face d)*p (A.vertex d)
  let u d := t d - t (A.next d)
  have e := I.pre_ok ok.regions
  have one : ∀ x y, A.rev x = A.rev y → x = y := fun x y h => by
    rw [←ok.dual x,←ok.dual y,h]
  have sum : add I.list u = 0 := by
    unfold u
    rw [add_sub,add_rename I e.one t,Int.sub_self]
  have eq : A.flux face p q = fun d => u d + u (A.rev d) := by
    funext d
    have h (x) : A.vertex (A.next x) = A.End x := ok.stars.fixed _
    unfold flux u t
    rw [ok.regions.fixed,ok.regions.fixed,h,h]
    unfold End
    rw [ok.dual,Int.sub_mul,Int.mul_sub,Int.mul_sub]
    omega
  rw [eq,add_plus,add_rename I one u,sum,Int.add_zero]

end Layout
end Planar.QCircuit
