module

public import Diameter.Machine.ScalarPrograms
public meta import Diameter.Machine.Emit

@[expose] public section

open Diameter Diameter.Machine Planar.QCircuit

set_option maxHeartbeats 2000000

/-! Frame inequalities for recursive scans and trees. -/
namespace Diameter.Machine

@[simp] theorem frameZero {X : Type} (x : X) (f : Nat → X → X) :
    @Nat.rec (fun _ => X) x f 0 = x := rfl

@[simp] theorem frameStep {X : Type} (x : X) (f : Nat → X → X) (k : Nat) :
    @Nat.rec (fun _ => X) x f (k+1) = f k (@Nat.rec (fun _ => X) x f k) := rfl

end Diameter.Machine

/-- Pay for all maximal direct charges and all reserved recursive calls.
The two cases needed most often are plain arithmetic and one test. -/
macro "pay_cases " x:ident : tactic => `(tactic|
  cases ($x) <;>
    simp [Safe,reserve,Meter.add,Meter.next,Nat.mul_add] <;>
      (first | omega | split <;> (try simp [reserve,Meter.add,Meter.next,Nat.mul_add]) <;> omega))

realize_program_with Search.Incidence.mark by
  intro a v j
  simp only
  split <;> simp <;> omega


realize_rec Diameter.Search.Incidence.fill by
  intro x U
  pay_cases x

realize_rec Diameter.Tour.put by
  intro a x z2 z3 U
  pay_cases x

realize_rec Diameter.Bid.scan by
  intro X g x U
  pay_cases x

realize_rec Diameter.Search.lookup by
  intro v x U
  pay_cases x

realize_rec Diameter.Multiple.writeLabels by
  intro x U
  pay_cases x

realize_rec Diameter.Positions.build by
  intro V K x z3 U
  pay_cases z3

realize_rec Diameter.Cycles.scan by
  intro D z1 K f g x z6 z7 z8 U
  pay_cases x

realize_rec Diameter.Cycles.all by
  intro D V z2 z3 K H f h T x U
  pay_cases x

realize_rec Diameter.Cycles.first by
  intro D V z2 H a x U
  pay_cases x

realize_rec Diameter.Multiple.freeze by
  intro V D z2 z3 K ord a b x U
  pay_cases x

realize_rec Diameter.Multiple.select by
  intro V D K order price x U
  pay_cases x

realize_rec Diameter.Numeric.le by
  intro x y i z3 U
  pay_cases z3

realize_rec Diameter.Scatter.fold by
  intro Y g x U
  pay_cases x

realize_rec Diameter.Rope.atPos by
  intro x a h i U
  pay_cases x

realize_rec Diameter.Minima.first by
  intro f lo x U
  pay_cases x

realize_rec Diameter.Grouped.find by
  intro G T ask t k x U
  pay_cases x

realize_rec Diameter.Grouped.scan by
  intro G T ask k gs x U
  pay_cases x

realize_rec Diameter.Envelope.winner by
  intro X A j x U
  pay_cases x

realize_rec Diameter.Buckets.fold by
  intro V key w x U
  pay_cases x

realize_rec Diameter.Layers.concat by
  intro V D m jobs x U
  pay_cases x

realize_rec Diameter.Cluster.label by
  intro D F P val x z5 U
  pay_cases x

realize_rec Diameter.Cluster.index by
  intro D F P x U
  pay_cases x

realize_rec Diameter.Masks.mark by
  intro D K x U
  pay_cases x

realize_rec Diameter.Climb.resolve by
  intro V K x z3 U
  pay_cases x

realize_rec Diameter.Climb.store by
  intro V K f x U
  pay_cases x

realize_rec Diameter.Climb.repeatDouble by
  intro V K xs x z4 U
  pay_cases x

realize_rec Diameter.Polygon.Tree.dump by
  intro a b t tail U
  pay_cases t

realize_rec Diameter.TimeLine.Book.get by
  intro A i x U
  pay_cases x

realize_rec Diameter.Cluster.trace by
  intro D F w x U
  pay_cases x

realize_rec Diameter.Cluster.search by
  intro D F w fallback x U
  pay_cases x

realize_rec Diameter.Climb.Route.get by
  intro V fallback x z3 U
  pay_cases x

realize_rec Diameter.Search.SeedArray.reduce by
  intro high x U
  pay_cases x

realize_rec Polygon.contest by
  intro V w x js U
  cases js
  · simp [Safe]
  rename_i j js
  pay_cases js

realize_rec Envelope.Choice.chunks by
  intro scale want penalty select g j U
  cases g
  · simp [Safe]
  pay_cases j

realize_rec Envelope.test by
  intro X A Q s q t U
  cases t <;> simp [Safe,reserve]
  · omega
  split
  · simp
  split <;> simp <;> omega

realize_rec Range.search by
  intro A f l u a s t U
  cases t <;> simp [Safe,reserve]
  split
  · simp
  split <;> simp [Nat.mul_add] <;> omega

realize_rec Range.make by
  intro X A key pack a h xs U
  cases xs <;> cases h <;> simp [Safe,reserve,Nat.mul_add] <;> omega

realize_rec Runs.groups by
  intro X p xs U
  cases xs
  · simp [Safe]
  rename_i x xs
  cases h : (Runs.groups p xs).out <;> simp [Safe,reserve,h] <;> omega

realize_program Search.Engine.update
realize_rec Search.Engine.visit by
  intro C T i j f h x jobs s U
  pay_cases jobs
realize_program Search.Engine.distribute
realize_rec Search.Engine.loop by
  intro C T i j f h a k x s U
  pay_cases k
realize_program Search.Engine.run
realize_program Search.tryArc
realize_program Search.solve
realize_program Search.direct
realize_program Search.shortestPaths
