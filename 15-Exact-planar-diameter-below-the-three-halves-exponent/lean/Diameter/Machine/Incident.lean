module

public import Diameter.Machine.SignedPasses
public import Diameter.Near.Original
public meta import Diameter.Machine.Emit

@[expose] public section

open Diameter Diameter.Machine Planar.QCircuit

set_option maxHeartbeats 2000000

/-! Metered distances across every edge, including missing directions. -/

realize_program_with Near.entry by pay_pass
realize_program Near.entries
realize_program_with Near.solveChild by pay_pass
realize_program_with Near.table by
  intro X Y F G v face n k N o i q I ds
  split
  · induction ds <;> simp [Meter.add,Wide.gather,mapFee] at * <;> omega
  simp
realize_program Near.group
realize_program_with Near.lastOnly by
  intro X Y F G face n h f k N o S I dec j op gs
  cases gs with
  | nil => simp
  | cons g ls =>
    cases h : ls.getLast? with
    | none => simp [h]
    | some last =>
      simp [h,Meter.add]
realize_program Near.key
realize_program_with Near.readAt by
  intros
  simp only
  split <;> simp <;> omega
realize_program_with Near.extract by pay_pass

namespace Diameter.Near
open Analysis Carve
variable {X Y F : Type} {G : Layout X Y} {face : Y → F}
  {B n h f k N W : Nat} {o : Origin G}
  (S : G.Sphere face n h f) (tri : G.Tri) (ok : G.Loopless) (start : Y)
  (I : Index o.Point N) (env : Environment B k W n h f N)
  [DecidableEq o.Point] [Inhabited o.Point]

realize_program duo
def chosen (rs : List Nat) :=
  let x := Start.hierarchy G S.vertices S.darts start (legalMap S tri ok)
    rs (separator k) k env.scratch
  let z := lastOnly S I (thin_clear env.space env.size W).opening x.out.2
  z.add (x.work+5)

realize_program_with chosen by pay_pass
end Diameter.Near

namespace Diameter.Near
open Analysis
open CycleRanks Padding Padding.Boundary

variable {V D F : Type} {A : Layout V D} {face : D → F} {w : D → Int}
  {W M n h f B k : Nat} (S : A.Sphere face n h f) (ok : A.Loopless) (d : D)

def fromRows {X : Type} (I : Index X n) (J : Index D h) (up : D → X × X)
    (proc : Nat → Meter (Answers X)) :=
  (extract I J up (proc 0)).add 5

def chartSolver (rs : List Nat) (lo : ∀ x, 0 ≤ w x) (C : Chart A.next face h)
    (r : Enumeration (Ring C.len)) (pre : Place C → Place C) (q : (bands C pre).Sound A)
    (env : Environment B k W (n+(r.n+f)) ((h+r.n+r.n)*3) (h+r.n+r.n) n) :
    Meter (Array Int) :=
  let t := q.join S.toValid ok
  let o := origin C pre q S.toValid ok M w lo
  let up := original C pre q S.toValid ok M w lo
  let down := project C pre q S.toValid ok M w lo
  let J : Index o.Point n :=
    ⟨fun x => S.vertices.key (down x),fun i => up (S.vertices.val i),
      fun x => by rw [S.vertices.left]; exact Boundary.back C pre q S.toValid ok M w lo x,
      fun i => S.vertices.right i⟩
  letI := Enumeration.equal J
  letI : Inhabited o.Point := ⟨up (A.vertex d)⟩
  fromRows J S.darts (fun i => (up (A.End i),up (A.vertex i))) (fun _ =>
    chosen (o:=o) (q.sphere S ok d r.ix S.faces) t.triangle t.loopless (native C d) J env rs)

variable (pos : ∀ x, 0 ≤ w x) (hi : ∀ x, w x ≤ (M : Int)) (e : Original B k W n h)

def atLevels (rs : List Nat) : Meter (Array Int) :=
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
  let t := chartSolver S ok d rs lo a.out r.out b.out.prev q
    (B:=B) (k:=k) (W:=W) (M:=M) (padded S ok d lo hi e).1
  ⟨t.out,a.work+r.work+b.work+30+10+t.work⟩

def concrete := atLevels S ok d pos hi e (duo B)

theorem concrete_eq :
    concrete S ok d pos hi e = incident S ok d pos hi e := rfl

realize_program fromRows
realize_program chartSolver
theorem chartCost (a r b t : Nat) :
    max a (max r (max b t)) ≤ a+r+b+30+10+t := by omega

realize_program_with atLevels by
  intros
  simp
  exact chartCost _ _ _ _
realize_program_with concrete by intros; simp
realize_as incident by concrete using concrete_eq

end Diameter.Near
