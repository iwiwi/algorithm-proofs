module

public import Interval.FastOnline

@[expose] public section

/-!
A machine on every legal stream, including output after each edit. This
version bounds preprocessing and peak space by a quadratic in width
and amortized update time by a cubic. It uses a fresh arena for each
batch. Previous arenas and the temporary storage of one entire edit are
included in peak, also on the edit that replaces the epoch.
-/
namespace Interval.Fast

structure Store where
  frames : Frames
  age : Nat
deriving Repr

def start (p : Params) (xs : Pool) : Result Store :=
  let v := openEpoch p.w xs
  let w := 1 + v.work
  ⟨⟨v.frames, 0⟩, report v.frames, w, w⟩

def advance (p : Params) (s : Store) (e : Edit) : Result Store :=
  let v := stage p.w s.frames e
  let w := 1 + v.work
  let old := usage s.frames
  if s.age + 1 < p.n then
    ⟨⟨v.frames, s.age+1⟩, report v.frames, w, old + w⟩
  else
    let b := rebase p.w v.frames
    ⟨⟨b.frames, 0⟩, report b.frames, w + b.work, old + w + b.work⟩

structure Invariant (p : Params) (xs : Pool) (s : Store) (reserve : Nat) : Prop where
  valid : Valid p.n xs
  bounded : Bounded p xs
  young : s.age < p.n
  ledger : ∃ c, Represents p.w s.age s.frames xs c ∧ reserve = c + budget p.w * s.age

variable {p : Params} {xs : Pool} {s : Store} {c : Nat}

theorem start_ok (v : Valid p.n xs) (b : Bounded p xs) :
    let r := start p xs
    Optimal xs 0 r.answer ∧ r.peak ≤ 2048 * scale p.w p.n ∧
      ∃ c, Invariant p xs r.state c ∧ r.work + c ≤ 2048 * scale p.w xs.length := by
  have size := v.2.1
  obtain ⟨c, r, bill⟩ := open_ok (word_of_valid v b) (Nat.le_trans size p.fits)
  have cap := scale_factor p.w xs.length
  rw [Nat.mul_succ] at cap
  have small := scale_le p.w xs.length
  have wider : scale p.w xs.length ≤ scale p.w p.n :=
    Nat.mul_le_mul_left _ (Nat.succ_le_succ size)
  simp only [start]
  exact ⟨r.answer, by omega, c, ⟨v, b, p.pos, c, r, by simp⟩, by omega⟩

theorem advance_ok {e : Edit} (inv : Invariant p xs s c) (a : Allowed p xs e) :
    let r := advance p s e
    Optimal (applyEdit xs e) 0 r.answer ∧ r.peak ≤ 2048 * scale p.w p.n ∧
      ∃ next, Invariant p (applyEdit xs e) r.state next ∧
        r.work + next ≤ 4 * budget p.w + c := by
  obtain ⟨v, b, age, cg, rep, ledger⟩ := inv
  have v' := valid_edit v a.1
  have b' := bounded_edit b a
  have len := v'.2.1
  obtain ⟨cn, r, bill, peak⟩ := rep.stage_ok v b a age
  simp only [advance]
  split
  next young =>
    try simp only
    refine ⟨r.answer, by omega, cn + budget p.w * (s.age+1),
      ⟨v', b', young, cn, r, rfl⟩, ?_⟩
    rw [Nat.mul_succ]
    omega
  next turn =>
    try simp only
    have eq : p.n = s.age + 1 := by omega
    obtain ⟨cr, reset, pay, temp⟩ := rebase_ok (word_of_valid v' b') (Nat.le_trans len p.fits) r
    have wider : scale p.w (applyEdit xs e).length ≤ scale p.w p.n :=
      Nat.mul_le_mul_left _ (Nat.succ_le_succ len)
    have cap := Nat.mul_le_mul_left (budget p.w) (Nat.succ_le_succ len)
    change budget p.w * ((applyEdit xs e).length + 1) ≤ budget p.w * (p.n + 1) at cap
    have fee := congrArg (fun n => budget p.w * (n+1)) eq
    simp only [Nat.mul_succ] at fee
    refine ⟨reset.answer, by omega, cr, ⟨v', b', p.pos, cr, reset, by simp⟩, ?_⟩
    rw [Nat.mul_succ _ p.n] at cap
    omega

/-- A stronger performance specification. -/
def StrongTarget {S} (m : Machine S) (K : Nat) : Prop :=
  ∀ (p : Params) (s : Pool) (es : List Edit),
    Valid p.n s → Bounded p s → Stream p s es →
    Checks m p (K * (p.w + 1)^2 * (p.n + 1)) s (m.init p s)
      (K * (p.w + 1)^2 * (s.length+1) + K * (p.w+1)^3 * es.length) es

theorem checks_mono {S} {m : Machine S} {xs : Pool} {r : Result S} {small large t u : Nat}
    {es : List Edit} (h : Checks m p small xs r t es) (st : small ≤ large) (tu : t ≤ u) :
    Checks m p large xs r u es := by
  induction es generalizing xs r t u with
  | nil => exact ⟨h.1, Nat.le_trans h.2.1 st, Nat.le_trans h.2.2 tu⟩
  | cons e es ih =>
    obtain ⟨ok, peak, paid, tail⟩ := h
    exact ⟨ok, Nat.le_trans peak st, Nat.le_trans paid tu, ih tail (by omega)⟩

theorem StrongTarget.target {S} {m : Machine S} {K : Nat} (ok : StrongTarget m K) :
    Target m K 3 := by
  intro p s es v b stream
  have le := Nat.mul_le_mul_left K (Nat.pow_le_pow_right (n := p.w+1)
    (Nat.succ_pos _) (show 2 ≤ 3 by decide))
  apply checks_mono (ok p s es v b stream) (Nat.mul_le_mul_right _ le)
  rw [Nat.mul_add _ (1+s.length), Nat.add_comm 1 s.length]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ le) _

/-- The work clock can be the uniform price or a finer tick count. -/
structure Clock (k : Nat) where
  first : Params → Pool → Nat
  step : Params → Store → Edit → Nat
  first_le : ∀ {p xs}, Valid p.n xs → Bounded p xs →
    first p xs ≤ k*(p.w+1)*(start p xs).work
  step_le : ∀ {p xs s c e}, Invariant p xs s c → Allowed p xs e →
    step p s e ≤ k*(p.w+1)*(advance p s e).work

def priceResult (k d ticks : Nat) (r : Result Store) : Result Store :=
  {r with work := ticks, peak := k*(d+1)*r.peak}

def machine {k : Nat} (clk : Clock k) : Machine Store where
  init p xs := priceResult k p.w (clk.first p xs) (start p xs)
  step p s e := priceResult k p.w (clk.step p s e) (advance p s e)

theorem space_eq (k d n : Nat) :
    k*(d+1)*(2048*scale d n) = k*2048*(d+1)^2*(n+1) := by
  rw [Nat.mul_mul_mul_comm, scale, Nat.pow_two]
  simp only [Nat.mul_assoc]

theorem time_eq (k d : Nat) :
    k*(d+1)*(4*budget d) = k*2048*(d+1)^3 := by
  unfold budget
  rw [← Nat.mul_assoc 4, Nat.mul_mul_mul_comm]
  rw [Nat.pow_succ (d+1) 2, Nat.mul_comm (d+1) ((d+1)^2)]

theorem Clock.strong {k : Nat} (clk : Clock k) :
    StrongTarget (machine clk) (k*2048) := by
  intro p s es valid bounds trace
  let charge := k*(p.w+1)
  let time := k*2048*(p.w+1)^3
  let space := k*2048*(p.w+1)^2*(p.n+1)
  have go (s : Pool) (r : Result Store) (credit budget : Nat) (es : List Edit)
      (hi : Invariant p s r.state credit) (ok : Optimal s 0 r.answer)
      (mem : r.peak ≤ space) (hs : Stream p s es)
      (pay : r.work + charge * credit + time * es.length ≤ budget) :
      Checks (machine clk) p space s r budget es := by
    induction es generalizing s r credit budget with
    | nil => exact ⟨ok, mem, by omega⟩
    | cons e es ih =>
      obtain ⟨allowed, more⟩ := hs
      obtain ⟨ok', mem', next, hi', cost⟩ := advance_ok hi allowed
      have priced := Nat.mul_le_mul_left (k*(p.w+1)) cost
      rw [Nat.mul_add (k*(p.w+1)), Nat.mul_add (k*(p.w+1)), time_eq] at priced
      have space' := Nat.mul_le_mul_left (k*(p.w+1)) mem'
      rw [space_eq] at space'
      have bill : clk.step p r.state e + charge * next ≤ time + charge * credit :=
        Nat.le_trans (Nat.add_le_add_right (clk.step_le hi allowed) _) priced
      simp only [List.length_cons, Nat.mul_succ] at pay
      refine ⟨ok, mem, by omega, ih _ ((machine clk).step p r.state e) next _ hi' ok' space' more ?_⟩
      change clk.step p r.state e + charge * next + time * es.length ≤ budget - r.work
      omega
  obtain ⟨ok, mem, credit, hi, pay⟩ := start_ok valid bounds
  have init := Nat.mul_le_mul_left (k*(p.w+1)) pay
  rw [Nat.mul_add, space_eq] at init
  have peak := Nat.mul_le_mul_left (k*(p.w+1)) mem
  rw [space_eq] at peak
  apply go s ((machine clk).init p s) credit _ es hi ok peak trace
  exact Nat.add_le_add_right (Nat.le_trans (Nat.add_le_add_right
    (clk.first_le valid bounds) _) init) _

def pricedClock : Clock 1 where
  first p xs := 1*(p.w+1)*(start p xs).work
  step p s e := 1*(p.w+1)*(advance p s e).work
  first_le _ _ := Nat.le_refl _
  step_le _ _ := Nat.le_refl _

def scheduler : Machine Store := machine pricedClock

theorem scheduler_strong : StrongTarget scheduler 2048 := pricedClock.strong

theorem scheduler_target : Target scheduler 2048 3 := scheduler_strong.target

end Interval.Fast
