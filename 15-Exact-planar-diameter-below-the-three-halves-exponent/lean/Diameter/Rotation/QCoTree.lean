module

public import Diameter.Rotation.QTree
public import Diameter.Rotation.Credit

@[expose] public section

/- Adapted from the rotation-system library in
   Breaking the Two-Thirds Barrier for Online Dynamic Planar Distances
   (Apache License 2.0). Modified for Lean 4.37 and the module system.
   See NOTICE and LICENSE. -/

namespace Planar.QCircuit
open Planar.Target Planar.Credit

variable {V D F : Type} {A : Layout V D} {face : D → F} {n h f : Nat}

theorem dominates {x : V} {xs : List V} (w : V → Nat) (m : x ∈ xs) : w x ≤ total w xs := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [total]
    rcases List.mem_cons.mp m with eq|tail
    · rw [eq]; omega
    · have := ih tail; omega

theorem Index.maximum (I : Index V n) (w : V → Nat) (P : V → Prop) (hit : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → w y ≤ w x := by
  let s := total w I.list
  have max (x) : w x ≤ s := dominates _ (I.all x)
  let test (k : Nat) := ∃ x, P x ∧ k = s - w x
  obtain ⟨a,ha⟩ := hit
  obtain ⟨k,⟨x,hx,rfl⟩,best⟩ := least_witness test (show test (s-w a) from ⟨a,ha,rfl⟩)
  refine ⟨x,hx,fun y hy => ?_⟩
  have := best (s-w y) ⟨y,hy,rfl⟩
  have := max x
  have := max y
  omega

namespace Layout

def Cross (A : Layout V D) (face : D → F) (P : F → Prop) (d : D) :=
  P (face d) ≠ P (face (A.rev d))

theorem Cross.turn {P : F → Prop} (ok : A.Valid face) {d : D} (h : A.Cross face P d) :
    A.Cross face P (A.rev d) := by
  rw [Cross,ok.dual]
  exact Ne.symm h

theorem across (ok : A.Valid face) (d : D) : face (A.rot d) = face (A.rev d) := by
  have e := ok.regions.fixed (A.rev d)
  rwa [next,ok.dual] at e

/-- The rotations at a vertex return to the same face value, even if
    that vertex appears several times along one face. -/
theorem other (ok : A.Valid face) {P : F → Prop} {d : D} (h : A.Cross face P d) :
    ∃ e, A.vertex e = A.vertex d ∧ A.Cross face P e ∧ e ≠ d := by
  apply Classical.byContradiction
  intro no
  let R (e : D) := A.vertex e = A.vertex d ∧ P (face e) = P (face (A.rot d))
  have step : ∀ e, R e → R (A.rot e) := by
    rintro e ⟨eq,val⟩
    refine ⟨(ok.stars.fixed e).trans eq,?_⟩
    by_cases same : e = d
    · rw [same]
    · have u : P (face e) = P (face (A.rev e)) :=
        Classical.byContradiction (fun diff => no ⟨e,eq,diff,same⟩)
      rw [across ok,←u,val]
  have v := (Along.transport R step (ok.stars.backward d) ⟨ok.stars.fixed _,rfl⟩).2
  exact h (v.trans (congrArg P (across ok d)))

theorem Tree.quiet (a : A.Tree) (ok : A.Valid face) (I : Index D h) (P : F → Prop)
    (same : ∀ d, a.outside d → P (face d) = P (face (A.rev d))) (d : D) :
    P (face d) = P (face (A.rev d)) := by
  apply Classical.byContradiction
  intro diff
  have use {e} (v : A.Cross face P e) : a.on e :=
    Classical.byContradiction (fun no => v (same e no))
  have hit : ∃ e, a.Up e ∧ A.Cross face P e := by
    rcases use (e:=d) diff with q|q
    · exact ⟨d,q,diff⟩
    · exact ⟨_,q,Cross.turn ok diff⟩
  obtain ⟨x,⟨up,hx⟩,mx⟩ := I.maximum (fun e => a.depth (A.vertex e))
    (fun e => a.Up e ∧ A.Cross face P e) hit
  obtain ⟨y,eq,hy,ne⟩ := other ok hx
  rcases use hy with uy|uy
  · exact ne (uy.2.symm.trans ((congrArg a.pick eq).trans up.2))
  · have bound := mx (A.rev y) ⟨uy,Cross.turn ok hy⟩
    have gt := a.up_strict uy
    rw [End,a.dual,eq] at gt
    exact Nat.not_le_of_lt gt bound

theorem Tree.co_span (a : A.Tree) (ok : A.Valid face) (I : Index D h) :
    (A.mirror face).Spans a.outside := by
  intro P step x y
  have same (d) (e : a.outside d) : P (face d) = P (face (A.rev d)) := by
    apply propext
    refine ⟨step d e,?_⟩
    have t : P (face (A.rev d)) → P (face (A.rev (A.rev d))) :=
      step _ ((a.sym_out d).mp e)
    rwa [ok.dual] at t
  exact ok.mirror.link P (fun d => Eq.mp (a.quiet ok I P same d)) x y

end Layout
end Planar.QCircuit
