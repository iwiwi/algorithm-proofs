module

public import Diameter.Machine.RankedPasses
public meta import Diameter.Machine.Emit

@[expose] public section

open Diameter Diameter.Machine Planar.QCircuit

set_option maxHeartbeats 2000000


/-! Layer preparation and global name tables. -/

realize_program Diameter.Layers.prepare
realize_program Diameter.Fan.build
realize_program Diameter.Tiny.globalNames
realize_program Diameter.Opening.Panel.topNames
realize_program Diameter.Decor.cut

/-!
# Specializing the padding interface

We keep the type of the vertex and dart arrays visible when passing
the map to the solver. The equivalence includes all work fields.
-/

namespace Diameter.Analysis

open CycleRanks Padding Padding.Boundary

variable {V D F : Type} {A : Layout V D} {face : D → F} {w : D → Int}
  {W n h f B k : Nat} (bonus : Reward V) (d : D)
  (S : A.Sphere face n h f) (ok : A.Loopless)

def chartSolver (lo : ∀ x, 0 ≤ w x) (C : Chart A.next face h)
    (r : Enumeration (Ring C.len)) (pre : Place C → Place C) (q : (bands C pre).Sound A)
    (env : Environment B k W (n+(r.n+f)) ((h+r.n+r.n)*3) (h+r.n+r.n) n) :
    Meter (V → Int) :=
  let t := q.join S.toValid ok
  let o := origin C pre q S.toValid ok W w lo
  let up := original C pre q S.toValid ok W w lo
  let down := project C pre q S.toValid ok W w lo
  let J : Index o.Point n :=
    ⟨fun x => S.vertices.key (down x),fun i => up (S.vertices.val i),
      fun x => by rw [S.vertices.left]; exact Boundary.back C pre q S.toValid ok W w lo x,
      fun i => S.vertices.right i⟩
  letI := Enumeration.equal J
  letI : Inhabited o.Point := ⟨up (A.vertex d)⟩
  let z := solver (o:=o) (q.sphere S ok d r.ix S.faces) t.triangle t.loopless (native C d)
    J (bonus.along down) B k W env
  ⟨z.out ∘ up,z.work+4⟩

variable (pos : ∀ x, 0 ≤ w x) (hi : ∀ x, w x ≤ (W : Int)) (e : Original B k W n h)

def concrete : Meter (V → Int) :=
  let lo := pos
  letI := Enumeration.equal S.darts
  letI : Inhabited D := ⟨d⟩
  have z : h+Record.grid h k+f ≤ 2^k := e.pad S
  have cap : h ≤ 2^k := by omega
  have fit : Record.grid h k ≤ 2^k := by omega
  let a := CycleRanks.build S.darts S.faces S.regions d cap (by omega)
  let r := Record.build a.out S.darts cap fit
  let b := equip a.out S.darts r.out.ix d
  have g : r.out.n ≤ Record.grid h k := Record.bound ..
  have q : b.out.Sound A := (equip_spec a.out S.toValid ok S.darts r.out.ix d
    (k:=k) (by omega)).1
  let t := chartSolver bonus d S ok lo a.out r.out b.out.prev q
    (B:=B) (k:=k) (W:=W) (e.padding S ok d lo hi).1
  ⟨t.out,a.work+r.work+b.work+30+10+t.work⟩

theorem concrete_eq :
    concrete bonus d S ok pos hi e = solveOriginal bonus d S ok pos hi e := rfl

end Diameter.Analysis
