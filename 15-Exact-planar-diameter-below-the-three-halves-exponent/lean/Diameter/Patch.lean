module

public import Diameter.OrbitArray
public import Diameter.SelectCut

@[expose] public section

/-!
# Embedded regions

Each dart remembers its original incidence. At ordinary corners the
successor on the face must still be the original successor. At a hole
we may instead jump over a whole interval of missing incidences.
-/

namespace Diameter

open Planar.QCircuit Planar.QPiece Planar.Target

variable {X Y V D F : Type} {G : Layout X Y} {A : Layout V D} {face : D → F}
  {ex : V → X} {ey : D → Y} {hot : D → Bool}

def Range (f : D → Y) (y : Y) := ∃ d, f d = y

structure Embedded (G : Layout X Y) (A : Layout V D) (ex : V → X) (ey : D → Y)
    (hot : D → Bool) : Prop where
  vertices : ∀ x y, ex x = ex y → x = y
  darts : ∀ d e, ey d = ey e → d = e
  head : ∀ d, ex (A.vertex d) = G.vertex (ey d)
  rev : ∀ d, ey (A.rev d) = G.rev (ey d)
  skip : ∀ d, Skip G.rot (Range ey) (G.rot (ey d)) (ey (A.rot d))
  whole : ∀ d, hot d = false → ey (A.next d) = G.next (ey d)

structure Patch (G : Layout X Y) where
  p : Piece
  s : Decor p
  point : p.V → X
  dart : p.D → Y
  sits : Embedded G p.A point dart s.port

theorem Embedded.congr (t : Embedded G A ex ey hot) {hot' : D → Bool}
    (eq : ∀ d, hot' d = hot d) : Embedded G A ex ey hot' := funext eq ▸ t

namespace Patch

variable (u : Patch G)

def inside : X → Prop := Range u.point

def kept : Y → Prop := Range u.dart

def marked (x : X) := ∃ d, u.p.region.port d ∧ G.vertex (u.dart d) = x

def Includes (v : Patch G) := (∀ x, v.inside x → u.inside x) ∧
  (∀ d, v.kept d → u.kept d)

def load : Meter Nat := ⟨(u.p.G.darts.list.filter u.s.port).length,4*u.p.h+1⟩

theorem measure : u.load.out = u.p.marks := by
  classical
  have eq : u.s.port = fun x => decide (u.p.region.port x) := by
    classical
    funext d
    exact Bool.eq_iff_iff.mpr (by simp [u.s.marked])
  change (u.p.G.darts.list.filter u.s.port).length = _
  rw [eq]; exact u.p.G.darts.len u.p.region.port

theorem belongs (d : u.p.D) : u.inside (G.vertex (u.dart d)) :=
  ⟨_,u.sits.head d⟩

theorem flip (d) (k : u.kept d) : u.kept (G.rev d) := by
  obtain ⟨a,rfl⟩ := k
  exact ⟨_,u.sits.rev a⟩

theorem surrounds (x : X) (m : u.inside x) :
    ∃ d, u.kept d ∧ G.vertex d = x := by
  obtain ⟨x,rfl⟩ := m
  obtain ⟨d,rfl⟩ := u.p.G.stars.full x
  exact ⟨_,⟨d,rfl⟩,(u.sits.head d).symm⟩

end Patch

namespace Embedded

theorem shrink {y z : Y} (p : Skip G.rot (Range ey) y z)
    {r : Y → Prop} (sub : ∀ d, r d → Range ey d) {w : Y}
    (tail : Skip G.rot r z w) : Skip G.rot r y w := by
  induction p with
  | hit => assumption
  | pass no _ ih => exact .pass (mt (sub _) no) (ih tail)

theorem collapse (t : Embedded G A ex ey hot)
    {S : D → Prop} {x y : D} (s : Skip A.rot S x y) :
    Skip G.rot (Range (fun d : {d // S d} => ey d.val)) (ey x) (ey y) := by
  induction s with
  | hit h => exact .hit ⟨⟨_,h⟩,rfl⟩
  | @pass d _ no _ ih =>
    refine .pass ?_ (shrink (t.skip d) (fun _ h => ?_) ih)
    · rintro ⟨x,e⟩
      exact no (t.darts _ _ e ▸ x.property)
    · obtain ⟨x,rfl⟩ := h
      exact ⟨_,rfl⟩

theorem child (u : Patch G) (P : u.p.region.Tile → Prop) (w : u.p.Bonded P)
    (flag : (u.p.region.side w).Dart → Bool)
    (iff : ∀ d, flag d ↔ (u.p.region.child u.p.G w).port d) :
    Embedded G (u.p.region.side w).small (fun x => u.point x.val)
      (fun d => u.dart d.val) flag := by
  let s := u.p.region.side w
  refine ⟨fun _ _ e => Subtype.ext (u.sits.vertices _ _ e),
    fun _ _ e => Subtype.ext (u.sits.darts _ _ e),fun d => u.sits.head d.val,
    fun d => u.sits.rev d.val,fun d => ?_,fun d => ?_⟩
  · refine shrink (u.sits.skip d.val) ?_
      (u.sits.collapse (s.ok.stars.advance s.keep d))
    rintro _ ⟨d,rfl⟩
    exact ⟨_,rfl⟩
  intro off
  have miss : ¬(u.p.region.child u.p.G w).port d := by rw [←iff,off]; decide
  have free := mt (u.p.region.child_port u.p.G w d).mpr miss
  have clean : ¬u.p.region.port d.val := fun h => free (.inl h)
  have own : u.p.region.owns P d.val :=
    Classical.byContradiction (fun h => free (.inr h))
  have keep : s.keep (u.p.A.next d.val) := .inl (by
    rw [Layout.Region.owns,u.p.region.base_adj _ clean]; exact own)
  rw [s.retain d keep]
  exact u.sits.whole _ (Bool.eq_false_iff.mpr (mt (u.s.marked _).mp clean))

end Embedded
end Diameter
