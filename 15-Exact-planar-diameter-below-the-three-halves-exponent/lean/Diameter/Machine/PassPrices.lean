module

public import Diameter.Machine.BasicPasses
public meta import Diameter.Machine.Emit

@[expose] public section

open Diameter Diameter.Machine Planar.QCircuit

set_option maxHeartbeats 2000000

/-! Standard charge comparisons for passes over arrays and incidence lists. -/

macro "pay_pass" : tactic => `(tactic|
  (intros; simp [Meter.add,Meter.next,Index.length,CycleOrder.path.machineCost,
    Planar.Credit.total.machineCost]; omega))

realize_program_with Opening.Live.clique by pay_pass
realize_program_with Multiple.join by pay_pass
realize_program_with Records.emit by pay_pass
realize_program_with RowPlan.initialEdits by pay_pass
realize_program_with Patch.load by pay_pass
realize_program_with Search.Flat.solve by pay_pass
realize_program_with Enumeration.filtered by pay_pass
realize_program_with Cycles.positions by pay_pass
realize_program_with Attach.book by pay_pass
realize_program_with CycleOrder.build by pay_pass
realize_program_with Injection.inverse by pay_pass
realize_program_with Buckets.build by pay_pass
realize_program_with Separator.sample by pay_pass
realize_program_with Enumeration.inverse by pay_pass

realize_program_with Book.intern by
  intros
  simp only
  split <;> simp <;> omega

realize_program_with Tiny.Data.offer by
  intro V U d s t u a b y
  cases a <;> simp <;> omega

realize_program_with SignalForest.find by
  intros
  simp only
  split <;> simp <;> omega

realize_program_with Cuts.Frame.emit by
  intros
  split <;> simp <;> omega

realize_program Int.natAbs

realize_program_with RowPlan.source by
  intro V n I s a x
  cases h : a.fromNode x <;> simp <;> omega

realize_program_with Cluster.alive by
  intro D F P t x
  cases h : x.rim <;> simp <;> omega

realize_program_with Cuts.gaps by
  intros
  simp [Cuts.lastIndex]
  omega

realize_raw Tiny.flags
realize_program_with Tiny.ranks by
  intros
  simp [Tiny.flags]
  omega

realize_closures Climb.query by
  simp only
  split <;> simp <;> omega

realize_closures Window.codes by
  simp [Planar.Credit.total.machineCost]
  omega

realize_program_with Enumeration.image by
  intro V D n h I J f test
  have e := List.length_filter_le (fun d => test d) J.list
  rw [J.length] at e
  simp [Index.length]
  omega

realize_program_with Tiny.access by
  intro X Y A o u it vs d x y
  cases h : Tiny.find o u vs x <;> simp <;> omega

realize_program_with Strings.earlier by
  intros
  simp only
  split <;> simp <;> omega

realize_program_with Polygon.integrate by
  intros
  simp only
  split <;> simp <;> omega

realize_program_with Cuts.Frame.Heavy.stamp by
  intros
  simp [Planar.Credit.total.machineCost]
  split <;> simp <;> omega

realize_program_with Polygon.probeGreen by
  intro q a b s
  rcases s with _ | ⟨⟨i,(_ | ⟨d,l,r⟩)⟩,s⟩ <;> simp

realize_program_with Polygon.probeRed by
  intro q a b s
  rcases s with _ | ⟨⟨i,(_ | ⟨d,l,r⟩)⟩,s⟩ <;> simp
namespace Diameter.Machine

theorem highestMass {X : Type} (f : X → Meter Int) (xs : List X) :
    xs.length ≤ (Meter.highest f xs).work := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases xs <;> simp [Meter.highest] at * <;> omega

theorem groupMass {X : Type} (p : Sort.Compare X) (xs : List X) :
    (Runs.groups p xs).out.length ≤ (Runs.groups p xs).work := by
  induction xs with
  | nil => simp [Runs.groups]
  | cons x xs ih =>
    rw [Runs.groups]
    dsimp only
    cases h : (Runs.groups p xs).out with
    | nil => simp
    | cons g gs =>
      rw [h] at ih
      simp only [List.length_cons] at ih
      simp only
      split <;> simp <;> omega

theorem nameMass {X : Type} (p : Sort.Compare X) (xs : List X) :
    (Runs.name p xs).out.length ≤ (Runs.name p xs).work := by
  have := groupMass p (Sort.order p xs).out
  simp [Runs.name,Meter.next]
  omega

theorem foldMass {X : Type} (f : X → Nat) (xs : List X) :
    xs.length ≤ (Scatter.fold f xs).work := by
  induction xs <;> simp [Scatter.fold] <;> omega

theorem scatterMass {X Y : Type} {n : Nat} (I : Index X n) (key : Y → X) (xs : List Y) :
    xs.length ≤ (Scatter.build I key xs).work := by
  have := foldMass (Cycles.code I ∘ key) xs
  simp [Scatter.build]
  omega

end Diameter.Machine



realize_program_with Names.pack by
  intro X n I a m
  have h := nameMass a.cmp I.list
  simp
  omega

realize_program_with Sort.unique by
  intro X key xs
  have h := nameMass (Sort.numbers key) xs
  simp
  omega

realize_program_with Columns.reps by
  intro a p n
  have h := nameMass (fun x y => Numeric.le x y 0 p.size) (Columns.records a p n).out
  simp [Numeric.names]
  omega

realize_program_with Cuts.Frame.children by
  intro b m n c d a
  have h := scatterMass (Index.fin m) a.parent (Index.fin n).list
  rw [Index.length] at h
  simp
  omega

realize_program_with Separator.treeBits by
  intro V D h J rev jobs
  have p := List.length_filter_le (fun x => decide (x.start = 0) && decide (0 < x.stop))
      (Trees.exclude rev jobs)
  simp [Trees.exclude_length] at p ⊢
  omega

realize_program_with Tiny.blocks by
  intro V label xs
  induction xs <;> simp [Meter.array,mapFee,Planar.Credit.total] at * <;> omega

realize_program_with Polygon.advance by
  intro q a b s t
  cases s <;> cases t <;> simp <;> omega
