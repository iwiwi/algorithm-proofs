module

public import Diameter.TargetSequence

@[expose] public section

/-!
# All eccentricities on a correctly padded instance

The semantic distance function occurs only in the proof. The data
read by the program are the marked map, its numbering, an initial
dart, and the target bonuses.
-/

namespace Diameter.Analysis

open Planar.QCircuit Carve Opening

variable {B k W n h f N : Nat} {X Y F : Type} {G : Layout X Y}
  {face : Y → F} {o : Origin G} {ht : X → Nat} {δ : o.Point → o.Point → Int}

abbrev solverBudget := batchBudget+10000

structure Environment (B k W n h f N : Nat) : Prop where
  space : Space B k
  weight : Power B W weightPower
  size : MapSize B n h f
  num : N ≤ n

namespace Environment

variable (e : Environment B k W n h f N)
include e

theorem capacity : N ≤ 2^k := Nat.le_of_lt (e.space.fits (e.size.vertices.down e.num) (by decide))

theorem scratch : 7*h+2 < 2^k := by
  have := e.size.darts
  power_setup e.space.toBase
  apply e.space.fits (i:=2*E) _ (by decide)
  closed_cost

end Environment

variable (S : G.Sphere face n h f) (tri : G.Tri) (ok : G.Loopless)
  (start : Y) (I : Index o.Point N) (bonus : Reward o.Point)

theorem legalMap (S : G.Sphere face n h f) (tri : G.Tri) (ok : G.Loopless) : Start.Legal G :=
  ⟨⟨_,_,_,_,_,⟨S⟩⟩,ok,tri⟩

variable [DecidableEq o.Point] [Inhabited o.Point]

def solver (B k W : Nat) (e : Environment B k W n h f N) : Meter (o.Point → Int) :=
  let x := Start.hierarchy G S.vertices S.darts start (legalMap S tri ok)
    (sizes B W) (separator k) k e.scratch
  let z := engine S tri ok I e.capacity bonus B W (wide_clear e.space e.weight e.size)
    (thin_clear e.space e.size W) x.out.2
  (Records.harvest I z.out).add (initPrice B W k+x.work+z.work+7)

variable {bonus}

theorem solver_spec (e : Environment B k W n h f N) (large : B^E ≤ h)
    (data : Costs o δ bonus (largeBlocks B W) ht n h) :
    let w := solver S tri ok start I bonus B k W e
    (∀ x Z, Z ≤ w.out x ↔ ∃ y, Z ≤ score δ bonus x y) ∧ Power B w.work (solverBudget+loss B W) := by
  let x := Start.hierarchy G S.vertices S.darts start (legalMap S tri ok)
    (sizes B W) (separator k) k e.scratch
  let z := engine S tri ok I e.capacity bonus B W (wide_clear e.space e.weight e.size)
    (thin_clear e.space e.size W) x.out.2
  obtain ⟨q,full,kept,no,c⟩ := Start.hierarchy_spec (I:=S.vertices) (J:=S.darts)
    (d:=start) (p:=legalMap S tri ok) (room:=e.scratch)
    (legal_sizes e.space.toBase large) (live B W k)
  obtain ⟨yes,l,time⟩ := engine_spec e.space e.weight S tri ok e.size I e.capacity
    data (separator_rank e.space.toBase) (live B W k) full kept no e.num q
  obtain ⟨values,y⟩ := Records.harvest_spec I e.capacity yes
  refine ⟨values,?_⟩
  have b := e.space.toBase
  power_setup b
  obtain ⟨hier,initial⟩ := hierarchy_price (W:=W) b e.size
  have nx : Power B x.work (E+4000) := hier.down c
  have nz : Power B z.work (batchBudget+loss B W+5) := time
  have len : Power B z.out.length (batchBudget+loss B W) := l
  have := e.size.vertices.down e.num
  have last : Power B (Records.harvest I z.out).work (batchBudget+loss B W+50) := by
    apply Power.down _ y
    unfold Records.harvestCost Scatter.fee
    scale_cases B W <;> closed_cost
  change Power B (initPrice B W k+x.work+z.work+7+(Records.harvest I z.out).work) _
  scale_cases B W <;> closed_cost

end Diameter.Analysis
