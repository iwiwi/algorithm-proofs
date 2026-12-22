module
public import Reach.CyclicCut

@[expose] public section

/-! Split a single labeled rotation. One of the two new cycles
receives a previously unused label. All other cycles keep their names. -/
namespace Reach.Wagner
open Flux Tape
variable {V X : Type} {s : Rig X} {p : X → V} {i j x : X} {a b : V}

open Classical in
noncomputable def rename (s : Rig X) (p : X → V) (i j : X) (b : V) (x : X) :=
  if Orbit (s.rotate i j).r j x then b else p x

theorem rotate_flat [Listed X] (good : s.flat) (same : Orbit s.r i j)
    (diff : ¬Orbit s.face i j) : (s.rotate i j).flat := by
  have ne : i ≠ j := by intro t; subst j; exact diff .nil
  have u : cycles (s.rotate i j).r = cycles s.r + 1 := split_count s.perm same ne
  have v : cycles (s.rotate i j).face + 1 = cycles s.face := join_count s.face_inj diff
  have e : (s.rotate i j).mass = s.mass := rfl
  unfold Rig.flat Rig.score at good ⊢
  omega

theorem merge_back [Listed X] (r : Orbit s.r i j) (n : i ≠ j) (x y : X) :
    Orbit s.r x y ↔ Orbit (s.rotate i j).r x y ∨
      (Orbit (s.rotate i j).r x i ∧ Orbit (s.rotate i j).r y j) ∨
      (Orbit (s.rotate i j).r x j ∧ Orbit (s.rotate i j).r y i) := by
  have k := turn_cases (x:=x) (y:=y) (turn_inj s.perm _ _) (split_turn s.perm r n)
  rw [turn_twice] at k
  exact k

theorem rename_at (s : Rig X) (p : X → V) (i j : X) (b : V) :
    rename s p i j b j = b := ite_eq_left (show Orbit (s.rotate i j).r j j from .nil)

theorem rename_old [Listed X] (star : locates s p) (r : Orbit s.r i j) (n : i ≠ j)
    (off : p x ≠ p j) (b : V) : rename s p i j b x = p x :=
  ite_eq_right (fun w => off ((star j x).mp ((merge_back r n j x).mpr (.inl w))).symm)

theorem rename_star [Listed X] (star : locates s p) (r : Orbit s.r i j)
    (n : i ≠ j) (fresh : ∀ z, p z ≠ b) :
    locates (s.rotate i j) (rename s p i j b) := by
  let f := (s.rotate i j).r
  have k : Inject f := (s.rotate i j).perm
  intro x y
  constructor
  · intro m
    have old := (star _ _).mp ((merge_back r n x y).mpr (.inl m))
    have q : Orbit f j x ↔ Orbit f j y :=
      ⟨fun w => w.trans m,fun w => w.trans (orb_rev k m)⟩
    by_cases t : Orbit f j x
    · exact (ite_eq_left t).trans (ite_eq_left (q.mp t)).symm
    exact (ite_eq_right t).trans (old.trans (ite_eq_right (mt q.mpr t)).symm)
  intro e
  by_cases l : Orbit f j x
  · by_cases u : Orbit f j y
    · exact (orb_rev k l).trans u
    exact (fresh y ((ite_eq_right u).symm.trans (e.symm.trans (ite_eq_left l)))).elim
  by_cases u : Orbit f j y
  · exact (fresh x ((ite_eq_right l).symm.trans (e.trans (ite_eq_left u)))).elim
  have old : p x = p y := (ite_eq_right l).symm.trans (e.trans (ite_eq_right u))
  rcases (merge_back r n x y).mp ((star _ _).mpr old) with w|⟨_,w⟩|⟨w,_⟩
  · exact w
  · exact (u (orb_rev k w)).elim
  exact (l (orb_rev k w)).elim

theorem rename_left [Listed X] {u v} (t : Ring s.r i (i::u ++ j::v))
    (m : x ∈ i::u) (b : V) : rename s p i j b x = p x := by
  have w := (cut_orbit s.perm t).mpr m
  exact ite_eq_right (fun f => split_witness t (w.trans (orb_rev (s.rotate i j).perm f)))

theorem rename_right [Listed X] {u v} (t : Ring s.r i (i::u ++ j::v))
    (m : x ∈ j::v) (b : V) : rename s p i j b x = b := by
  have k := (cut_orbit s.perm t.recut).mpr m
  rw [turn_sym] at k
  exact ite_eq_left k

end Reach.Wagner
