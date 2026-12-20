module

public import Interval.FrameMeasure

@[expose] public section

/-!
Refinement to structural tick counts, for the same states as the charged
machine. The peak is a bound on allocated record units in the epoch arena,
including the old arena when replacing it.
-/
namespace Interval.Meter

def stageTicks (d : Nat) (s : Frames) : Edit → Nat
  | .put i => carryTicks d 0 [i] s
  | .del k => popTicks d k s

def resetTicks (d : Nat) (s : Frames) : Nat :=
  2 + gatherTicks s + (members s).length + s.length + pushTicks d (members s) []

def reportTicks (s : Frames) : Nat := 2 + s.length + peekTicks 0 0 (patches s)

def startTicks (p : Params) (xs : Pool) : Nat :=
  2 + pushTicks p.w xs [] + reportTicks (openEpoch p.w xs).frames

def advanceTicks (p : Params) (s : Store) (e : Edit) : Nat :=
  let t := (stage p.w s.frames e).frames
  4 + stageTicks p.w s.frames e +
    if s.age+1 < p.n then reportTicks t
    else resetTicks p.w t + reportTicks (rebase p.w t).frames

variable {p : Params} {xs : Pool} {s : Store} {e : Edit} {c d age : Nat} {fs : Frames}

theorem clean_of_rep (r : Represents d age fs xs c) : cleanFrames d fs := by
  obtain ⟨_, _, ch, _, _⟩ := r.sound
  exact clean_chain ch

theorem report_le (r : Represents d age fs xs c) : reportTicks fs ≤ 12 * price d := by
  have := width_le_price d
  have cap := r.layout.length
  have cc := clean_of_rep r
  have := peek_le 0 0 cc.1 (by simp [patches]; omega)
  unfold reportTicks
  omega

theorem empty_clean (d : Nat) : cleanFrames d [] :=
  ⟨by simp [readyStack, patches], by simp⟩

theorem reset_le (r : Represents d age fs xs c) :
    resetTicks d fs ≤ 64 * price d * (rebase d fs).work := by
  have unit := width_le_price d
  have list := gather_le (clean_of_rep r)
  have push := push_le (d+1) (members fs) (empty_clean d) (Nat.zero_le _)
  have pays := Nat.mul_le_mul_right (members fs).length
    (show 3*d+1+1 ≤ 64 * price d by omega)
  have scans := Nat.mul_le_mul_right fs.length (show 3 ≤ 64 * price d by omega)
  rw [Nat.add_mul (3*d+1), Nat.one_mul] at pays
  simp only [resetTicks, rebase, openEpoch, Nat.mul_add, Nat.mul_one]
  omega

theorem stage_le (inv : Invariant p xs s c) (a : Allowed p xs e) :
    stageTicks p.w s.frames e ≤ 64 * price p.w * (stage p.w s.frames e).work := by
  obtain ⟨_, r, _, _⟩ := inv.ledger
  have cap : s.frames.length ≤ p.w + 2 := by simpa using r.layout.length
  have shape := clean_of_rep r
  cases e with
  | put i => exact carry_le 0 [i] shape cap
  | del k =>
    obtain ⟨pool, _, ch, pm, _⟩ := r.sound
    have u : Unique pool := Unique.perm (p := xs) inv.valid.1 pm.symm
    have hit : k ∈ pool.map Job.key := (pm.symm.map Job.key).subset a.1
    obtain ⟨_, _, _, got, _⟩ := pop_ok ch u hit
    simp only [stage, stageTicks, got]
    exact (pop_le shape cap got).2.2

theorem start_le (v : Valid p.n xs) (b : Bounded p xs) :
    startTicks p xs ≤ 64 * price p.w * (start p xs).work := by
  obtain ⟨_, r, _⟩ := open_ok (word_of_valid v b) (Nat.le_trans v.2.1 p.fits)
  have := report_le r
  have := width_le_price p.w
  have pushBill := push_le (p.w+1) xs (empty_clean p.w) (Nat.zero_le _)
  simp only [startTicks, start, Nat.mul_add, Nat.mul_one]
  change _ + _ + _ ≤ 64 * price p.w + 64 * price p.w * (push p.w (p.w+1) xs []).work
  omega

theorem advance_le (inv : Invariant p xs s c) (a : Allowed p xs e) :
    advanceTicks p s e ≤ 64 * price p.w * (advance p s e).work := by
  have change := stage_le inv a
  have bill := width_le_price p.w
  obtain ⟨_, rep, _, _⟩ := inv.ledger
  obtain ⟨_, r, _⟩ := rep.stage_ok inv.valid inv.bounded a inv.young
  simp only [advanceTicks, advance]
  split
  · have := report_le r
    simp only [Nat.mul_add, Nat.mul_one]
    omega
  · have cost := reset_le r
    have v := valid_edit inv.valid a.1
    have b := bounded_edit inv.bounded a
    obtain ⟨_, rr, _⟩ := rebase_ok (word_of_valid v b) (Nat.le_trans v.2.1 p.fits) r
    have := report_le rr
    simp only [Nat.mul_add, Nat.mul_one]
    omega

def fine (d ticks : Nat) (r : Result Store) : Result Store :=
  {r with work := ticks, peak := 64 * price d * r.peak}

def clocked : Machine Store where
  init p xs := fine p.w (startTicks p xs) (start p xs)
  step p s e := fine p.w (advanceTicks p s e) (advance p s e)

theorem full_price (d : Nat) : 64 * price d * (4 * budget d) = 131072 * (d+1)^5 := by
  rw [Nat.mul_assoc, price_budget, ← Nat.mul_assoc]

def checkedLedger : Amortized clocked 131072 5 where
  inv p xs st cash := ∃ c, Invariant p xs st c ∧ cash = 64 * price p.w * c
  init p xs v b := by
    obtain ⟨ok, peak, c, inv, bill⟩ := start_ok v b
    refine ⟨ok, ?_, 64 * price p.w * c, ⟨c, inv, rfl⟩, ?_⟩
    · have raw := Nat.mul_le_mul_left (64 * price p.w) peak
      rw [← Nat.mul_assoc, full_price] at raw
      exact raw
    · have raw := Nat.mul_le_mul_left (64 * price p.w) bill
      rw [← Nat.mul_assoc, full_price, Nat.mul_add] at raw
      exact Nat.le_trans (Nat.add_le_add_right (start_le v b) _) raw
  step p xs st cash e v allowed := by
    obtain ⟨c, inv, rfl⟩ := v
    obtain ⟨ok, peak, next, inv', bill⟩ := advance_ok inv allowed
    refine ⟨ok, ?_, 64 * price p.w * next, ⟨next, inv', rfl⟩, ?_⟩
    · have raw := Nat.mul_le_mul_left (64 * price p.w) peak
      rw [← Nat.mul_assoc, full_price] at raw
      exact raw
    · have raw := Nat.mul_le_mul_left (64 * price p.w) bill
      rw [Nat.mul_add, Nat.mul_add, full_price] at raw
      exact Nat.le_trans (Nat.add_le_add_right (advance_le inv allowed) _) raw

/-- A second end-to-end theorem with structural work counts. -/
theorem clocked_target : Target clocked 131072 5 := checkedLedger.target

end Interval.Meter
