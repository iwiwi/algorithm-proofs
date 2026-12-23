module

public import Diameter.Facial

@[expose] public section

/-!
# Finite sums for the signed-transition search
-/

namespace Diameter

open Planar.QCircuit
open scoped Classical

variable {V D F : Type} {A : Layout V D} {face : D → F} {n h f : Nat}

theorem sum_ext (xs : List D) {p q : D → Int} (eq : ∀ x ∈ xs, p x = q x) :
    add xs p = add xs q := by
  have := add_zero xs (fun d => p d - q d) fun d hd => Int.sub_eq_zero_of_eq (eq d hd)
  rw [add_sub] at this
  omega

theorem sum_flip (xs : List D) (ys : List F) (p : D → F → Int) :
    add xs (fun d => add ys (p d)) = add ys (fun y => add xs (fun d => p d y)) := by
  induction xs with
  | nil => exact (add_zero ys _ (fun _ _ => rfl)).symm
  | cons x xs ih => simp only [cons,ih,add_plus]

theorem sum_single (I : Index D h) (p : D → Int) (x : D)
    (z : ∀ d, d ≠ x → p d = 0) : add I.list p = p x := by
  rw [add_perm (List.perm_cons_erase (I.all x)),cons,add_zero,Int.add_zero]
  exact fun d hd => z d (I.unique.mem_erase_iff.mp hd).1

theorem sum_triple (I : Index D h) (p : D → Int) {x y z : D}
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (zero : ∀ d, d ≠ x → d ≠ y → d ≠ z → p d = 0) : add I.list p = p x + p y + p z := by
  have hy := I.unique.mem_erase_iff.mpr ⟨Ne.symm xy,I.all y⟩
  have hz := (I.unique.erase x).mem_erase_iff.mpr
    ⟨Ne.symm yz,I.unique.mem_erase_iff.mpr ⟨Ne.symm xz,I.all z⟩⟩
  rw [add_perm (List.perm_cons_erase (I.all x)),cons,
    add_perm (List.perm_cons_erase hy),cons,add_perm (List.perm_cons_erase hz),cons,
    add_zero,Int.add_zero,Int.add_assoc]
  intro d hd
  obtain ⟨dz,m⟩ := ((I.unique.erase x).erase y).mem_erase_iff.mp hd
  obtain ⟨dy,m⟩ := (I.unique.erase x).mem_erase_iff.mp m
  exact zero d (I.unique.mem_erase_iff.mp m).1 dy dz

theorem sum_nonneg (xs : List F) (p : F → Int) (pos : ∀ y ∈ xs, 0 ≤ p y) :
    0 ≤ add xs p := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons y ys ih =>
    rw [cons]
    exact Int.add_nonneg (pos y (by simp)) (ih fun x m => pos x (by simp [m]))

theorem sum_bound (xs : List F) (u : xs.Nodup) (p : F → Int) (pos : ∀ y ∈ xs, 0 ≤ p y)
    {y} (m : y ∈ xs) : p y ≤ add xs p := by
  rw [add_perm (List.perm_cons_erase m), cons]
  have := sum_nonneg (xs.erase y) p (fun x hx => pos x ((u.mem_erase_iff.mp hx).2))
  omega

theorem sum_strict_two (I : Index F f) (p : F → Int) (pos : ∀ y, 0 ≤ p y)
    {x y : F} (ne : x ≠ y) (one : 0 < p x) (two : 0 < p y) : 2 ≤ add I.list p := by
  rw [add_perm (List.perm_cons_erase (I.all x)), cons]
  have := sum_bound _ (I.unique.erase x) p (fun z _ => pos z)
    (I.unique.mem_erase_iff.mpr ⟨Ne.symm ne,I.all y⟩)
  omega

/-- Accumulated charge of the darts with a particular incident face. -/
noncomputable def around (I : Index D h) (face : D → F) (w : D → Int) (u : F) : Int :=
  add I.list (fun d => if face d = u then w d else 0)

theorem around_sum (I : Index D h) (J : Index F f) (face : D → F) (w : D → Int) :
    add J.list (around I face w) = add I.list w := by
  unfold around
  rw [sum_flip]
  apply sum_ext
  intro d _
  rw [sum_single J _ (face d) (by intro u ne; simp [Ne.symm ne])]
  simp

theorem around_choice (I : Index D h) (J : Index F f) (face : D → F)
    (w : D → Int) (P : F → Prop) :
    add J.list (fun y => if P y then around I face w y else 0) =
    add I.list (fun d => if P (face d) then w d else 0) := by
  rw [←around_sum I J face]
  apply sum_ext
  intro y _
  unfold around
  split
  · rename_i yes
    apply sum_ext
    intro d _
    by_cases same : face d = y <;> simp [same,yes]
  · rename_i no
    apply Eq.symm
    apply add_zero
    intro d _
    by_cases same : face d = y <;> simp [same,no]

theorem around_plus (I : Index D h) (face : D → F) (p q : D → Int) (x : F) :
    around I face (fun d => p d + q d) x = around I face p x + around I face q x := by
  unfold around
  rw [←add_plus]
  apply sum_ext
  intro d _
  split <;> simp

def Skew (A : Layout V D) (w : D → Int) := ∀ d, w (A.rev d) = -w d

theorem rev_one (ok : A.Valid face) : ∀ d e, A.rev d = A.rev e → d = e := by
  intro d e eq
  rw [←ok.dual d,←ok.dual e,eq]

theorem cancel_skew {w : D → Int} (ok : A.Valid face) (I : Index D h) (skew : Skew A w) :
    add I.list w = 0 := by
  have z : add I.list (fun d => w d + w (A.rev d)) = 0 :=
    add_zero _ _ fun d _ => by rw [skew d]; omega
  rw [add_plus,add_rename I (rev_one ok)] at z
  omega

theorem cancel_faces {w : D → Int} (S : A.Sphere face n h f) (skew : Skew A w) :
    add S.faces.list (around S.darts face w) = 0 := by
  rw [around_sum]
  exact cancel_skew S.toValid S.darts skew

def gradient (A : Layout V D) (π : V → Int) (d : D) := π (A.vertex d) - π (A.End d)

theorem gradient_skew (ok : A.Valid face) (π : V → Int) : Skew A (gradient A π) := by
  intro d
  simp [gradient,Layout.End,ok.dual,Int.neg_sub]

theorem around_gradient (ok : A.Valid face) (I : Index D h) (π : V → Int) (z : F) :
    around I face (gradient A π) z = 0 := by
  let p d := if face d = z then π (A.vertex d) else 0
  have eq : around I face (gradient A π) z = add I.list (fun d => p d - p (A.next d)) := by
    apply sum_ext
    intro d _
    have same : A.vertex (A.next d) = A.End d := ok.stars.fixed _
    unfold p gradient
    rw [same,ok.regions.fixed]
    split <;> simp
  rw [eq,add_sub,add_rename I (I.pre_ok ok.regions).one,Int.sub_self]

end Diameter
