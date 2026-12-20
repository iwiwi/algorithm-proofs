module

public import Interval.FastFrameMeasure

@[expose] public section

/-!
Structural clock for the complete directed machine. The tick recurrences
describe one execution, with eager optional charges. Evaluating the
mathematical cost functions alongside the program in an interpreter may
re-evaluate subexpressions. These costs are for the program itself.
-/
namespace Interval.Fast.Meter

def stageTicks (d : Nat) (s : Frames) : Edit → Nat
  | .put i => carryTicks d 0 [i] s
  | .del k =>
    popTicks d k s +
    match pop d k s with
    | none => 0
    | some (_, u) => carryTicks d 0 [] u.frames

def resetTicks (d : Nat) (s : Frames) : Nat :=
  2 + gatherTicks s + (members s).length + s.length + pushTicks d (members s) []

def startTicks (p : Params) (xs : Pool) : Nat := 5 + pushTicks p.w xs []

def advanceTicks (p : Params) (s : Store) (e : Edit) : Nat :=
  let t := (stage p.w s.frames e).frames
  8 + s.frames.length + stageTicks p.w s.frames e +
    if s.age+1 < p.n then 0 else resetTicks p.w t

variable {p : Params} {xs : Pool} {s : Store} {e : Edit} {c d age : Nat} {fs : Frames}

theorem clean_of_rep (r : Represents d age fs xs c) : CleanBags d fs := by
  obtain ⟨_, _, ch, _, _⟩ := r.sound
  exact clean_chain ch

theorem reset_le (r : Represents d age fs xs c) :
    resetTicks d fs ≤ 64*(d+1)*(rebase d fs).work := by
  have items := gather_le (clean_of_rep r)
  have push := push_le d (d+1) (members fs) []
  have pays := Nat.mul_le_mul_right (members fs).length
    (show 3*d+1+1 ≤ 64*(d+1) by omega)
  have scans := Nat.mul_le_mul_right fs.length (show 3 ≤ 64*(d+1) by omega)
  rw [Nat.add_mul (3*d+1), Nat.one_mul] at pays
  simp only [resetTicks, rebase, openEpoch, Nat.mul_add (64*(d+1)), Nat.mul_one]
  omega

theorem stage_le (inv : Invariant p xs s c) (a : Allowed p xs e) :
    stageTicks p.w s.frames e ≤ 64*(p.w+1)*(stage p.w s.frames e).work := by
  obtain ⟨_, r, _⟩ := inv.ledger
  have shape := clean_of_rep r
  cases e with
  | put i => exact carry_le 0 [i] shape
  | del k =>
    obtain ⟨pool, _, ch, pm, _⟩ := r.sound
    have u : Unique pool := Unique.perm (p := xs) inv.valid.1 pm.symm
    have hit : k ∈ pool.map Job.key := (pm.symm.map Job.key).subset a.1
    obtain ⟨_, v, _, got, _, _, after, _⟩ := pop_ok ch u hit
    have removal := pop_le shape got
    have creation := carry_le 0 [] (clean_chain after)
    simp only [stage, stageTicks, got, Nat.mul_add (64*(p.w+1))]
    exact Nat.add_le_add removal creation

theorem start_le (p : Params) (xs : Pool) :
    startTicks p xs ≤ 64*(p.w+1)*(start p xs).work := by
  have := push_le p.w (p.w+1) xs []
  simp only [startTicks, start, openEpoch, Nat.mul_add (64*(p.w+1)), Nat.mul_one]
  omega

theorem advance_le (inv : Invariant p xs s c) (a : Allowed p xs e) :
    advanceTicks p s e ≤ 64*(p.w+1)*(advance p s e).work := by
  have change := stage_le inv a
  obtain ⟨_, rep, _⟩ := inv.ledger
  have len := rep.layout.length
  obtain ⟨_, r, _⟩ := rep.stage_ok inv.valid inv.bounded a inv.young
  simp only [advanceTicks, advance]
  split
  · simp only [Nat.mul_add (64*(p.w+1)), Nat.mul_one]
    omega
  · have cost := reset_le r
    simp only [Nat.mul_add (64*(p.w+1)), Nat.mul_one]
    omega

def clock : Clock 64 where
  first := startTicks
  step := advanceTicks
  first_le := fun _ _ => start_le _ _
  step_le := advance_le

def clocked : Machine Store := machine clock

/-- Complete result in the structural tick model. -/
theorem clocked_strong : StrongTarget clocked 131072 := clock.strong

theorem clocked_target : Target clocked 131072 3 := clocked_strong.target

end Interval.Fast.Meter
