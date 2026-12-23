module

public import Diameter.Minor

@[expose] public section

namespace Diameter.Minor

open Planar.QCircuit Planar.Target

variable {V D F : Type} {A : Layout V D} {face : D → F}
  {c : V → Nat} {i n h f : Nat} {x y : D}

theorem central_same (cl : Complete A c) (ok : A.Valid face)
    (cx : c (A.vertex x) = 0) (cy : c (A.vertex y) = 0) :
    (remove cl ok).Same (face x) (face y) := by
  intro Q glue
  have one {d e : D} (central : c (A.vertex d) = 0)
      (equal : A.vertex d = A.vertex e) : Q (face d) = Q (face e) := by
    have t := (ok.stars.iff d e).mp equal
    induction t with
    | refl => rfl
    | @more b p ih =>
      have same := (ok.stars.iff d b).mpr p
      have gone : ¬ (remove cl ok).keep b := fun yes => yes.1 (same ▸ central)
      rw [Layout.across ok]
      exact (ih same).trans (glue b gone)
  let U v := ∀ d, A.vertex d = v → Q (face d)
  have step : A.Inside (fun v => c v = 0) U := by
    intro d a b
    have e := glue d (fun h => h.1 a)
    refine propext ⟨?_,?_⟩
    · intro p t eq
      exact Eq.mp (e.trans (one b eq.symm)) (p d rfl)
    · intro p t eq
      exact Eq.mp (e.symm.trans (one a eq.symm)) (p (A.rev d) rfl)
  have same := cl.connected 0 U step _ _ cx cy
  exact propext ⟨fun p => (Eq.mp same (fun _ eq => Eq.mp (one cx eq.symm) p)) y rfl,
    fun p => (Eq.mpr same (fun _ eq => Eq.mp (one cy eq.symm) p)) x rfl⟩

theorem contact_same (cl : Complete A c) (ok : A.Valid face)
    (cx : c (A.End x) = 0) (cy : c (A.End y) = 0) :
    (remove cl ok).Same (face x) (face y) := by
  intro Q glue
  exact (glue x (fun k => k.2 cx)).trans
    ((central_same (x:=A.rev x) (y:=A.rev y) cl ok cx cy Q glue).trans
      (glue y (fun k => k.2 cy)).symm)

theorem expose (cl : Complete A c) (ok : A.Valid face) (pos : i ≠ 0) (lt : i < 5) :
    let s := remove cl ok
    ∃ d : s.Dart, c (s.small.vertex d).val = i ∧
      ∀ z, c (A.End z) = 0 → s.Same (face d.val) (face z) := by
  intro s
  obtain ⟨x,hx,endx⟩ := cl.contact i 0 lt (by decide) pos
  obtain ⟨y,ky,same⟩ := cl.active ok (x:=A.vertex x) (by omega)
  obtain ⟨t,sk⟩ := Skip.find ((ok.stars.iff _ _).mp same.symm) ky
  have vert := (ok.stars.iff _ _).mpr sk.along
  refine ⟨⟨t,sk.kept⟩,(congrArg c vert).symm.trans hx,?_⟩
  intro z endz Q glue
  have across : ∀ d, ¬keep A c d → Q (face d) = Q (face (A.rot d)) := by
    intro d h
    rw [Layout.across ok]
    exact glue d h
  exact (sk.invariant (fun d => Q (face d)) across).symm.trans
    (contact_same cl ok endx endz Q glue)

theorem four_points (cl : Complete A c) (sphere : A.Sphere face n h f) :
    let s := remove cl sphere.toValid
    ∃ d : Nat → s.Dart, (∀ j, j < 4 → c (s.small.vertex (d j)).val = j+1) ∧
      ∀ j, j < 4 → s.label (d 0) = s.label (d j) := by
  intro s
  obtain ⟨z,_,endz⟩ := cl.contact 1 0 (by decide) (by decide) (by decide)
  have all (j : Nat) : ∃ t : s.Dart, (j < 4 → c (s.small.vertex t).val = j+1) ∧
      s.Same (face t.val) (face z) := by
    by_cases p : j < 4
    · obtain ⟨t,u,g⟩ := expose cl sphere.toValid (i:=j+1) (by omega) (by omega)
      exact ⟨t,fun _ => u,g z endz⟩
    · obtain ⟨t,_,g⟩ := expose cl sphere.toValid (i:=1) (by decide) (by decide)
      exact ⟨t,fun h => (p h).elim,g z endz⟩
  let d := fun j => (all j).choose
  refine ⟨d,fun j => (all j).choose_spec.1,?_⟩
  intro j _
  apply (s.labels sphere _ _).mpr
  intro Q keepers
  exact ((all 0).choose_spec.2 Q keepers).trans ((all j).choose_spec.2 Q keepers).symm

end Diameter.Minor
