module

public import Diameter.Machine.MergePasses
public import Diameter.Price.Projection
public meta import Diameter.Machine.Emit

@[expose] public section

open Diameter Diameter.Machine Planar.QCircuit

set_option maxHeartbeats 2000000

/-! Price computation with explicit types for the padded columns. -/

namespace Diameter.Price
open Analysis
section
variable {X Y : Type} {G : Layout X Y} {n k B h : Nat} {F : Type} {face : Y → F} {f : Nat}
  (S : G.Sphere face n h f) (tri : G.Tri) (ok : G.Loopless) (d : Y)
  (b : Space B k) (size : MapSize B n h f)

def applyRoot (r : Patch G → Meter Table) : Meter Table :=
  let p : Start.Legal G := ⟨⟨_,_,_,_,_,⟨S⟩⟩,ok,tri⟩
  let u := Start.start G S.vertices S.darts d p (room b size).2
  u.next r

def fastRoot (w : Y → Int) := applyRoot S tri ok d b size (stage32 S.vertices k B w)

theorem fast_eq (w : Y → Int) :
    fastRoot S tri ok d b size w = triangulation S tri ok d b size w := rfl

realize_program applyRoot
realize_program fastRoot
realize_as triangulation by fastRoot using fast_eq

end
end Diameter.Price
realize_program Price.raiseBy
realize_program Price.transfer
realize_program Price.pull

namespace Diameter.Price

open Analysis Padding Padding.Boundary CycleRanks

variable {X Y F : Type} {A : Layout X Y} {face : Y → F} {n h f k B W M : Nat}
  {w : Y → Int} (S : A.Sphere face n h f) (ok : A.Loopless) (d : Y)
  (lo : ∀ e, -(M : Int) ≤ w e) (hi : ∀ e, w e ≤ (M : Int)) (env : Original B k W n h)

def readThrough {V : Type} {a : Nat} (I : Index X n) (J : Index V a)
    (g : X → V) (proc : Nat → Meter Table) :=
  (proc 0).next (pull I J g)

realize_program readThrough

def priceChart (C : Chart A.next face h) (r : Enumeration (Ring C.len))
    (pre : Place C → Place C) (q : (bands C pre).Sound A)
    (size : MapSize B (n+(r.n+f)) ((h+r.n+r.n)*3) (h+r.n+r.n)) :=
  let t := q.join S.toValid ok
  let o := origin C pre q S.toValid ok (2*M) (raiseBy w M) (low lo)
  let up := original C pre q S.toValid ok (2*M) (raiseBy w M) (low lo)
  let J := q.sphere S ok d r.ix S.faces
  readThrough S.vertices J.vertices (fun x => (up x).val)
    (fun _ => triangulation J t.triangle t.loopless (native C d) env.space size (transfer o M n))

def numberedPrice : Meter (Array Int) :=
  letI := Enumeration.equal S.darts
  letI : Inhabited Y := ⟨d⟩
  have z : h+Record.grid h k+f ≤ 2^k := env.pad S
  have cap : h ≤ 2^k := by omega
  have fit : Record.grid h k ≤ 2^k := by omega
  let a := CycleRanks.build S.darts S.faces S.regions d cap (by omega)
  let r := Record.build a.out S.darts cap fit
  let b := equip a.out S.darts r.out.ix d
  have g : r.out.n ≤ Record.grid h k := Record.bound ..
  have q : b.out.Sound A := (equip_spec a.out S.toValid ok S.darts r.out.ix d
    (k:=k) (by omega)).1
  let t := priceChart S ok d lo env a.out r.out b.out.prev q
    (pad_charge S ok d lo hi env).1
  ⟨t.out,a.work+r.work+b.work+30+10+t.work⟩

theorem numbered_eq :
    numberedPrice S ok d lo hi env = obtainPrice S ok d lo hi env := rfl

realize_program priceChart
realize_program_with numberedPrice by intros; simp; omega
realize_as obtainPrice by numberedPrice using numbered_eq

end Diameter.Price
