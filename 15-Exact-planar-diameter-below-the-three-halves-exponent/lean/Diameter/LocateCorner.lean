module

public import Diameter.Injection

@[expose] public section

namespace Diameter.Opening

open Planar.Target Planar.QCircuit Planar.QFace Cycles

variable {X Y F : Type} {G : Layout X Y} {u : Patch G} {face : Y → F}
  {x : X} {y : Y} {h n k : Nat}

theorem seek (S : G.Valid face) (t : Y → Bool) (ok : ∀ y, t y ↔ u.kept y)
    [Inhabited Y] (J : Index Y h) (cap : h ≤ 2^k) (inside : u.inside (G.vertex y)) :
    Skip G.rot u.kept y ((OrbitArray.build J (OrbitArray.step G.rot t) k).out y).jump := by
  obtain ⟨d,hit,e⟩ := u.surrounds _ inside
  obtain ⟨i,b,p⟩ := short J ((S.stars.iff y d).mp e.symm)
  rw [(OrbitArray.build_spec ..).1,(pass ..).after]
  exact OrbitArray.skip ok i _ (by omega) (p.symm ▸ hit)

theorem skip_inside (S : G.Valid face) {z : Y} (s : Skip G.rot u.kept y z) :
    u.inside (G.vertex y) := by
  rw [(S.stars.iff ..).mpr s.along]
  obtain ⟨d,rfl⟩ := s.kept
  exact u.belongs _

def locate (u : Patch G) (J : Index Y h) (S : G.Valid face) (cap : h ≤ 2^k) :
    Meter (Atlas u) :=
  letI : Inhabited Y := ⟨u.dart u.s.start⟩
  let a := Injection.inverse u.p.G.darts J u.dart
  let test := Injection.present a.out
  have keys : ∀ y d, a.out y = some d ↔ u.dart d = y :=
    (Injection.inverse_spec u.sits.darts u.p.G.darts J cap).1
  let q := OrbitArray.build J (OrbitArray.step G.rot test) k
  let dst y := (q.out y).jump
  let act (y) := if test (dst y) then true else false
  have seen (y) (p : u.inside (G.vertex y)) : Skip G.rot u.kept y (dst y) :=
    seek S test (Injection.present_iff keys) J cap p
  have travel (y) : Along G.rot y (dst y) := by
    unfold dst q
    rw [(OrbitArray.build_spec ..).1,(pass ..).after]
    refine Planar.Target.Along.lift id ?_ (follows (OrbitArray.step G.rot test) y _)
    intro d
    dsimp [OrbitArray.step]
    split
    · exact .refl
    exact .more .refl
  have pos (y) (e : act y) : u.inside (G.vertex y) := by
    have m : u.kept (dst y) := (Injection.present_iff keys _).mp (by simpa [act] using e)
    rw [(S.stars.iff ..).mpr (travel y)]
    obtain ⟨d,h⟩ := m
    rw [←h]
    exact u.belongs _
  have neg (y) (e : ¬ act y) : ¬ u.inside (G.vertex y) := by
    intro p
    have q := (Injection.present_iff keys _).mpr (seen y p).kept
    exact e (ite_eq_left q)
  let slot (y : Y) : Node u :=
    if e : act y then .inr ((a.out (dst y)).getD u.s.start)
    else .inl ⟨G.vertex y,neg y e⟩
  have fits (y : Y) (h : act y) : u.dart ((a.out (dst y)).getD u.s.start) = dst y := by
    obtain ⟨d,p⟩ := (seen y (pos y h)).kept
    rw [(keys _ _).mpr p]; exact p
  have loc (y d) : slot y = .inr d ↔ Skip G.rot u.kept y (u.dart d) := by
    unfold slot
    split
    next e =>
      have q := seen y (pos y e)
      rw [Sum.inr.injEq]
      constructor
      · rintro rfl
        rw [fits y e]; exact q
      exact fun t => u.sits.darts _ _ ((fits y e).trans (q.unique t))
    next e =>
      exact ⟨fun q => by contradiction,fun t => (neg y e (skip_inside S t)).elim⟩
  have maps (y) : project u (slot y) = G.vertex y := by
    unfold slot
    split
    next e => rw [project,fits y e]; exact ((S.stars.iff ..).mpr (travel y)).symm
    rfl
  ⟨⟨a.out,slot,keys,loc,maps⟩,a.work+q.work+8⟩

def locateCost (p h k : Nat) := Injection.fee p h k + OrbitArray.roundsCost h k + 8

theorem locate_cost (u : Patch G) (J : Index Y h) (S : G.Valid face) (cap : h ≤ 2^k) :
    (locate u J S cap).work ≤ locateCost u.p.h h k := by
  letI : Inhabited Y := ⟨u.dart u.s.start⟩
  exact Nat.add_le_add_right (Nat.add_le_add
    (Injection.inverse_spec u.sits.darts u.p.G.darts J cap).2
    (OrbitArray.build_spec ..).2) _

end Diameter.Opening
