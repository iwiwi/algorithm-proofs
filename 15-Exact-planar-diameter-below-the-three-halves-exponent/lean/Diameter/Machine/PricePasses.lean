module

public import Diameter.Machine.LeafPasses
public import Diameter.Price.FaceJobs
public meta import Diameter.Machine.Emit

@[expose] public section

open Diameter Diameter.Machine Planar.QCircuit

set_option maxHeartbeats 2000000

/-! Compiling relaxation, price extension and cached queries. -/

realize_program Diameter.instInhabitedTrie.default
realize_program Diameter.instInhabitedTrie
realize_program Price.atVertex

realize_rec Price.keepMin by
  intro X n I xs U
  pay_cases xs

realize_rec Price.putAll by
  intros
  rename_i xs U
  pay_cases xs

realize_program_with Price.step by pay_pass
realize_rec Price.loop by
  intro X n I f t U
  pay_cases t

realize_program Price.raw
realize_program Price.plain
realize_record Price.Zone
realize_program_with Price.Zone.get by pay_pass
realize_program_with Price.Zone.offer by pay_pass
realize_program Price.Zone.nearest
realize_program Price.Zone.write
realize_program_with Price.liftPrices by pay_pass
realize_program_with Price.settle by pay_pass
realize_program Price.propose
realize_program Price.pairs
realize_program Price.together
realize_program Price.ordinary
realize_program Price.count
realize_program Price.bin
realize_program_with Price.keyed by pay_pass
realize_program_with Price.gap by pay_pass
realize_program Price.differences
realize_program_with Price.exceeds by pay_pass
realize_program Price.test

realize_rec Price.choose by
  intro X f x xs U
  pay_cases xs

realize_program Price.whole
realize_program Price.single
realize_program_with Price.cell by
  intro X n I a s xs ys d
  cases xs <;> cases ys <;> simp [Meter.add]
  split <;> omega

realize_closures Price.jobs by
  intros
  generalize r.out = xs
  induction xs <;> simp [mapFee,Meter.gatherAll,Planar.Credit.total] at * <;> omega
realize_program Price.rectangle
realize_program Price.faceJobs
realize_program Price.rimJobs
realize_program Price.zoneJobs
realize_program_with Price.rapid by pay_pass
