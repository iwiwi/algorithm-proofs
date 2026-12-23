module

public import Diameter.Machine.HierarchyProofs
public meta import Diameter.Machine.Emit

@[expose] public section

open Diameter Diameter.Machine Planar.QCircuit

set_option maxHeartbeats 2000000

/-! The complete call on the padded map and the concrete interface to the original vertices. -/

namespace Diameter.Machine

theorem gatherCharge {X Y : Type} (xs : List X) (f : X → Meter (List Y)) :
    mapFee xs (fun x => (f x).work) ≤ (Meter.gatherAll xs f).work := by
  induction xs <;> simp [mapFee,Meter.gatherAll,Planar.Credit.total] at * <;> omega

end Diameter.Machine

realize_program_with Opening.Compact.panels by
  intros
  simp
  apply gatherCharge
realize_program_with Opening.exteriorRun by
  intros
  simp [Meter.add]
  omega
realize_program Carve.outerGroup
realize_program Carve.outerLayer
realize_program_with Carve.middle by
  intros
  simp [Meter.add,Carve.maxSize.machineCost]
  omega
realize_program Carve.middles
realize_program_with Carve.batchLayers by
  intros
  simp [Meter.add,Carve.concat]
  omega
realize_program_with Analysis.engine by
  intro k n h f N X Y F G face o S tri ok I cap bonus dec i B W ca cb gs
  cases gs with
  | nil => simp
  | cons g ls =>
    cases h : ls.getLast? <;> simp [h,Meter.add] <;> omega
namespace Diameter.Analysis
open Planar.QCircuit Carve Opening
variable {n h f N : Nat} {X Y F : Type} {G : Layout X Y}
  {face : Y → F} {o : Origin G}
  (S : G.Sphere face n h f) (tri : G.Tri) (ok : G.Loopless)
  (start : Y) (I : Index o.Point N) (bonus : Reward o.Point)
  [DecidableEq o.Point] [Inhabited o.Point]

def runLevels (B k W : Nat) (e : Environment B k W n h f N) (rs : List Nat) :
    Meter (o.Point → Int) :=
  let x := Start.hierarchy G S.vertices S.darts start (legalMap S tri ok)
    rs (separator k) k e.scratch
  let z := engine S tri ok I e.capacity bonus B W (wide_clear e.space e.weight e.size)
    (thin_clear e.space e.size W) x.out.2
  (Records.harvest I z.out).add (initPrice B W k+x.work+z.work+7)

realize_program_with runLevels by
  intros
  simp [Meter.add]
  omega

def combined (B k W : Nat) (e : Environment B k W n h f N) :=
  runLevels S tri ok start I bonus B k W e (sizes B W)

theorem combined_eq (B k W : Nat) (e : Environment B k W n h f N) :
    combined S tri ok start I bonus B k W e = solver S tri ok start I bonus B k W e := rfl

realize_program_with combined by
  intros
  simp only [runLevels,Meter.add_work,initPrice,sizes_length,levels.machineCost,firstLevel,high,low]
  refine Nat.max_le.mpr ⟨?_,Nat.le_refl _⟩
  simp [jump]
  split
  · omega
  split <;> omega
realize_as solver by combined using combined_eq

end Diameter.Analysis

realize_program_with Analysis.chartSolver by intros; simp
