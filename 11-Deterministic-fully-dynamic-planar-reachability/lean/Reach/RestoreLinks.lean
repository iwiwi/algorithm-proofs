module
public import Reach.TwoChords

@[expose] public section

/-! Reinsert the contracted edge. The corners at both ends of
the edge provide the two-step face walks for the diagonals. -/
namespace Reach.Wagner
open Flux Tape
variable {V X : Type} {G : Rel V} {s : Rig X} {p : X → V}
variable {i j : X} {a b u v : V}

def restored (s : Rig X) (p : X → V) (a b u v x y : V) :=
  ink s p x y ∨ pairOf a b x y ∨ pairOf b u x y ∨ pairOf a v x y

theorem restored.rev {x y} (t : restored s p a b u v x y) :
    restored s p a b u v y x :=
  t.imp ink_rev (Or.imp pair_rev (Or.imp pair_rev pair_rev))

theorem restore_pair [Listed X] (sym : both G) (k : clean G) (l : linked G)
    (m : locates s p) (live : ∀ x, endAt G (p x)) (flat : s.flat)
    (ab : G a b) (ma : p i = a) (mb : p j = b) (face : Orbit s.face i j)
    (mu : p (s.face i) = u) (mv : p (s.face j) = v)
    (nu : ¬two a b u) (nv : ¬two a b v)
    (need : ∀ x y, G x y → restored s p a b u v x y) :
    Nonempty (Drawing G) := by
  have n := end_ne k ab
  have ne : i ≠ j := fun e => n (ma.symm.trans ((congrArg p e).trans mb))
  have fi : s.face i ≠ i := fun e => nu (.inl (mu.symm.trans ((congrArg p e).trans ma)))
  have fj : s.face i ≠ j := fun e => nu (.inr (mu.symm.trans ((congrArg p e).trans mb)))
  have gi : s.face j ≠ i := fun e => nv (.inl (mv.symm.trans ((congrArg p e).trans ma)))
  have gj : s.face j ≠ j := fun e => nv (.inr (mv.symm.trans ((congrArg p e).trans mb)))
  let d := chord s i j
  let q := extend p a b
  obtain ⟨star,fit⟩ := chord_good flat m ma mb n face
  have r : Orbit d.face (.inr true) (.inl (s.face i)) :=
    (Path.edge (E:=Step d.face) (chord_backward s ne)).step (chord_still fi fj)
  have t : q (.inr true) ≠ q (.inl (s.face i)) := fun e =>
    nu (.inr (mu.symm.trans e.symm))
  have w : q (.inr false) ≠ q (.inl (s.face j)) := fun e =>
    nv (.inl (mv.symm.trans e.symm))
  refine close_two sym k l star (extend_live live sym ab) fit t r w
    (chord_forward s i j) (chord_still gi gj) ?_ ?_
  · refine ⟨?_,fun e => fj (Sum.inl.inj e.symm),?_,fun e => ne (s.face_inj (Sum.inl.inj e.symm))⟩
    · intro e; cases e
    intro e; cases e
  intro x y e
  change ink d q x y ∨ pairOf b (p (s.face i)) x y ∨ pairOf a (p (s.face j)) x y
  rw [mu,mv]
  rcases need x y e with t|t|t
  · exact .inl (chord_old i j a b t)
  · exact .inl (pair_ink t (chord_new s p i j a b))
  exact .inr t

theorem restore_pendant [Listed X] (sym : both G) (k : clean G) (l : linked G)
    (m : locates s p) (live : ∀ x, endAt G (p x)) (flat : s.flat)
    (ab : G a b) (ma : p i = a) (fresh : ∀ z, p z ≠ b)
    (mu : p (s.face i) = u) (nu : ¬two a b u)
    (need : ∀ x y, G x y → restored s p a b u u x y) :
    Nonempty (Drawing G) := by
  have n := end_ne k ab
  have fi : s.face i ≠ i := fun e => nu (.inl (mu.symm.trans ((congrArg p e).trans ma)))
  let d := pendant s i
  let q := extend p a b
  have r : Orbit d.face (.inr true) (.inl (s.face i)) :=
    (Path.edge (E:=Step d.face) (pendant_face s i)).step (pendant_still fi)
  have t : b ≠ u := fun e => nu (.inr e.symm)
  refine close_one sym k l (pendant_star m ma n fresh) (extend_live live sym ab)
    (s.flat_paste seed flat seed_flat i false) (show q (.inr true) = b from rfl)
    (show q (.inl (s.face i)) = u from mu) t r ?_
  intro x y e
  rcases need x y e with g|g|g|g
  · exact .inl (pendant_old i a b g)
  · exact .inl (pair_ink g (pendant_new s p i a b))
  · exact .inr g
  have h : s.t i ≠ i := fun w => nu (.inl
    (mu.symm.trans ((m.next (s.t i)).trans ((congrArg p w).trans ma))))
  have inkU : ink s p a u := ⟨i,h,ma,(m.next _).symm.trans mu⟩
  exact .inl (pendant_old i a b (pair_ink g inkU))

end Reach.Wagner
