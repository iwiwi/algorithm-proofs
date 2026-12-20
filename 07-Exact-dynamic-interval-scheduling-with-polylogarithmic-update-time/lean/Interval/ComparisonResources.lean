module

public import Interval.ComparisonMeasure

@[expose] public section

namespace Interval.OrderedKeys.Meter

variable {τ : Domain}

def clocked (τ : Domain) : Machine (State τ) τ.T where
  init p xs :=
    let r := openOuter p xs
    {r with work := openTicks p xs + 1, peak := unit p*r.peak}
  step p s e :=
    let r := editOuter p s e
    {r with work := editTicks p s e, peak := unit p*r.peak}

theorem time_le (p : Params) :
    unit p * (5*income p) ≤ 209715200000 * (p.w+1)^4 := by
  change 128*width p * _ ≤ _
  rw [Nat.mul_assoc 128]
  have h := Nat.mul_le_mul_left 128 (price_time p)
  rw [← Nat.mul_assoc 128 1638400000] at h
  exact h

theorem space_le (p : Params) :
    unit p * (3*capacity p) ≤ 209715200000 * (p.w+1)^2 * (p.n+1) := by
  change 128*width p * _ ≤ _
  rw [Nat.mul_assoc 128]
  have h := Nat.mul_le_mul_left 128 (price_space p)
  rw [← Nat.mul_assoc 128 (1638400000 * (p.w+1)^2), ← Nat.mul_assoc 128 1638400000] at h
  exact h

/-- An unbounded-endpoint result with an explicit traversal clock.
The field p.w only controls the number of handle slots. -/
theorem clocked_target (τ : Domain) : ComparisonTarget (clocked τ) 209715200000 := by
  intro p s es valid trace
  let time := 209715200000 * (p.w+1)^4
  let space := 209715200000 * (p.w+1)^2 * (p.n+1)
  have go (s : Pool τ.T) (r : Result (State τ)) (c budget : Nat) (es : List (Edit τ.T))
      (hi : Outer p s r.state c) (ok : MaximumPacking s r.answer) (mem : r.peak ≤ space)
      (hs : LegalStream p.n s es)
      (pay : r.work + unit p*c + time*es.length ≤ budget) :
      answerChecks (clocked τ) p space s r budget es := by
    induction es generalizing s r c budget with
    | nil => exact ⟨ok, mem, by omega⟩
    | cons e es ih =>
      obtain ⟨allowed, more⟩ := hs
      obtain ⟨ok', mem', next, hi', cost⟩ := outer_step hi allowed
      have priced := Nat.mul_le_mul_left (unit p) cost
      rw [Nat.mul_add, Nat.mul_add] at priced
      have cap := Nat.le_trans (Nat.mul_le_mul_left (unit p) mem') (space_le p)
      have timeCap : unit p * (5*income p) ≤ time := time_le p
      have cert := edit_le hi allowed
      simp only [List.length_cons, Nat.mul_succ] at pay
      refine ⟨ok, mem, by omega, ih _ ((clocked τ).step p r.state e) next _ hi' ok' cap more ?_⟩
      change editTicks p r.state e + unit p * next +
        time * es.length ≤ budget - r.work
      omega
  obtain ⟨ok, mem, c, hi, pay⟩ := outer_start (p := p) valid
  have cap := Nat.le_trans (Nat.mul_le_mul_left (unit p) mem) (space_le p)
  apply go s ((clocked τ).init p s) c _ es hi ok cap trace
  have init := Nat.mul_le_mul_left (unit p) pay
  rw [Nat.mul_add, ← Nat.mul_assoc] at init
  have cert : openTicks p s+1 ≤ unit p * (openOuter p s).work := open_le valid
  rw [Nat.mul_add _ (1+s.length)]
  exact Nat.add_le_add_right (Nat.le_trans (Nat.add_le_add_right cert _)
    (Nat.le_trans init (Nat.mul_le_mul_right _ (time_le p)))) _

end Interval.OrderedKeys.Meter
