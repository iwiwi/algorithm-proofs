module

public import Interval.Online

@[expose] public section

/-!
The costed machine. A block of work (one bisection visit, end-trie descent,
batch or enumeration unit, or answer) is priced at (w+1)^2. Peak is charged
for every allocated block since the last arena change, including both arenas
during replacement. See the report for the word-operation interpretation.
-/
namespace Interval

structure Store where
  frames : Frames
  age : Nat
  used : Nat
deriving Repr

def start (p : Params) (xs : Pool) : Result Store :=
  let a := openEpoch p.w xs
  let work := 1 + a.work
  ⟨⟨a.frames, 0, work⟩, report a.frames, work, work⟩

def advance (p : Params) (s : Store) (e : Edit) : Result Store :=
  let a := stage p.w s.frames e
  let work := 1 + a.work
  if s.age + 1 < p.n then
    ⟨⟨a.frames, s.age+1, s.used + work⟩, report a.frames, work, s.used + work⟩
  else
    let b := rebase p.w a.frames
    ⟨⟨b.frames, 0, b.work⟩, report b.frames, work + b.work, s.used + work + b.work⟩

def price (d : Nat) := (d+1)^2

def priced (d : Nat) (r : Result Store) : Result Store :=
  { r with work := price d * r.work, peak := price d * r.peak }

def scheduler : Machine Store where
  init p xs := priced p.w (start p xs)
  step p s e := priced p.w (advance p s e)

structure Invariant (p : Params) (xs : Pool) (s : Store) (reserve : Nat) : Prop where
  valid : Valid p.n xs
  bounded : Bounded p xs
  young : s.age < p.n
  ledger : ∃ c,
    Represents p.w s.age s.frames xs c ∧
    s.used + c ≤ budget p.w * (p.n+1) + budget p.w * s.age ∧
    reserve = c + budget p.w * s.age

variable {p : Params} {xs : Pool} {s : Store} {c : Nat}

theorem start_ok (v : Valid p.n xs) (b : Bounded p xs) :
    let r := start p xs
    Optimal xs 0 r.answer ∧ r.peak ≤ 4 * budget p.w * (p.n+1) ∧
      ∃ c, Invariant p xs r.state c ∧ r.work + c ≤ 4 * budget p.w * (1 + xs.length) := by
  have size := v.2.1
  obtain ⟨c, r, bill⟩ := open_ok (word_of_valid v b) (Nat.le_trans size p.fits)
  have small := (rates p.w).2.2.2
  have cap := Nat.mul_le_mul_right xs.length (rates p.w).1
  have init : 1 + (openEpoch p.w xs).work + c ≤ budget p.w * (xs.length + 1) := by
    rw [Nat.mul_succ]
    rw [Nat.add_mul] at cap
    omega
  have room := Nat.mul_le_mul_left (budget p.w) (Nat.succ_le_succ size)
  change budget p.w * (xs.length+1) ≤ budget p.w * (p.n+1) at room
  simp only [start]
  refine ⟨r.answer, ?_, c, ⟨v, b, p.pos, c, r, ?_, by simp⟩, ?_⟩
  · rw [Nat.mul_assoc]
    omega
  · simp only [Nat.mul_zero]; omega
  · rw [Nat.add_comm 1 xs.length, Nat.mul_assoc]; omega

theorem advance_ok {e : Edit} (inv : Invariant p xs s c) (a : Allowed p xs e) :
    let r := advance p s e
    Optimal (applyEdit xs e) 0 r.answer ∧ r.peak ≤ 4 * budget p.w * (p.n+1) ∧
      ∃ next, Invariant p (applyEdit xs e) r.state next ∧
        r.work + next ≤ 4 * budget p.w + c := by
  obtain ⟨v, b, age, cg, rep, use, ledger⟩ := inv
  have v' := valid_edit v a.1
  have b' := bounded_edit b a
  have len := v'.2.1
  obtain ⟨cn, r, bill⟩ := rep.stage_ok v b a age
  have base := Nat.mul_le_mul_left (budget p.w) (show s.age + 1 ≤ p.n + 1 by omega)
  rw [Nat.mul_succ (budget p.w) s.age] at base
  simp only [advance]
  split
  next young =>
    try simp only
    refine ⟨r.answer, ?_, cn + budget p.w * (s.age+1),
      ⟨v', b', young, cn, r, ?_, rfl⟩, ?_⟩
    · rw [Nat.mul_assoc]; omega
    · simp only [Nat.mul_succ (budget p.w) s.age]; omega
    · rw [Nat.mul_succ]; omega
  next turn =>
    try simp only
    have eq : p.n = s.age + 1 := by omega
    obtain ⟨cr, reset, pay⟩ := rebase_ok (word_of_valid v' b') (Nat.le_trans len p.fits) r
    have cap := Nat.mul_le_mul_left (budget p.w) (Nat.succ_le_succ len)
    change budget p.w * ((applyEdit xs e).length + 1) ≤ budget p.w * (p.n + 1) at cap
    have price := congrArg (fun n => budget p.w * (n+1)) eq
    simp only [Nat.mul_succ] at price
    refine ⟨reset.answer, ?_, cr, ⟨v', b', p.pos, cr, reset, ?_, by simp⟩, ?_⟩
    · rw [Nat.mul_assoc]; omega
    · simp only [Nat.mul_zero]; omega
    · rw [Nat.mul_succ _ p.n] at cap; omega

theorem price_budget (d : Nat) : price d * (4 * budget d) = 2048 * (d+1)^5 := by
  unfold price budget
  rw [← Nat.mul_assoc 4, Nat.mul_left_comm, ← Nat.pow_add]

def schedulerLedger : Amortized scheduler 2048 5 where
  inv p xs st cash := ∃ c, Invariant p xs st c ∧ cash = price p.w * c
  init p xs v b := by
    obtain ⟨ok, peak, c, inv, bill⟩ := start_ok v b
    refine ⟨ok, ?_, price p.w * c, ⟨c, inv, rfl⟩, ?_⟩
    · have raw := Nat.mul_le_mul_left (price p.w) peak
      rw [← Nat.mul_assoc, price_budget] at raw
      exact raw
    · have raw := Nat.mul_le_mul_left (price p.w) bill
      rw [← Nat.mul_assoc, price_budget, Nat.mul_add] at raw
      exact raw
  step p xs st cash e v allowed := by
    obtain ⟨c, inv, rfl⟩ := v
    obtain ⟨ok, peak, next, inv', bill⟩ := advance_ok inv allowed
    refine ⟨ok, ?_, price p.w * next, ⟨next, inv', rfl⟩, ?_⟩
    · have raw := Nat.mul_le_mul_left (price p.w) peak
      rw [← Nat.mul_assoc, price_budget] at raw
      exact raw
    · have raw := Nat.mul_le_mul_left (price p.w) bill
      rw [Nat.mul_add, Nat.mul_add, price_budget] at raw
      exact raw

/-- The full online result in the priced block model. -/
theorem scheduler_target : Target scheduler 2048 5 := schedulerLedger.target

end Interval
