module

public import RangeMode.Spec

@[expose] public section

/-!
The cost attached to a computation counts sequential word operations.
Read-only tables are specified by their accessors. In particular a call to a
table is not considered free. The "charge" constants allow scalar instructions
and control flow, as detailed in the report. This is an algorithm-level
cost model, separate from Target.lean's instruction semantics.
-/
namespace RangeMode

structure Work (α : Type) where
  val : α
  time : Nat
deriving Repr

namespace Work
def charge {α : Type} (cost : Nat) (w : Work α) : Work α :=
  ⟨w.val, cost + w.time⟩
end Work

namespace Search

/-- Search a transition in [lo,lo+2^h]. lo fails and lo+2^h passes.
    The answer is the *last failure*, or equivalently the 0-based index
    of the element causing the first success of a prefix predicate.
    No monotonicity is needed if any such transition will do. -/
def boundary (test : Nat → Work Bool) : Nat → Nat → Work Nat
  | 0, lo => ⟨lo, 2⟩
  | h+1, lo =>
    let mid := lo + 2^h
    let q := test mid
    Work.charge (10 + q.time) (boundary test h (if q.val then lo else mid))

theorem boundary_spec {test : Nat → Work Bool} {h lo : Nat}
    (hl : (test lo).val = false) (hu : (test (lo + 2^h)).val = true) :
    let i := (boundary test h lo).val
    lo ≤ i ∧ i < lo + 2^h ∧ (test i).val = false ∧ (test (i+1)).val = true := by
  induction h generalizing lo with
  | zero => exact ⟨Nat.le_refl _, Nat.lt_succ_self _, hl, hu⟩
  | succ h ih =>
    rw [boundary, Nat.pow_succ] at *
    dsimp [Work.charge]
    cases ht : (test (lo + 2 ^ h)).val with
    | false =>
      have hx := ih (lo := lo + 2^h) ht (by
        rw [show lo + 2^h + 2^h = lo + 2^h * 2 by omega]; exact hu)
      simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp at hx
      exact ⟨by omega, by omega, hx.2.2⟩
    | true =>
      have hx := ih hl ht
      simp only [↓reduceIte]
      dsimp at hx
      exact ⟨hx.1, by omega, hx.2.2⟩

theorem boundary_time {test : Nat → Work Bool} {T : Nat}
    (hT : ∀ i, (test i).time ≤ T) (h lo : Nat) :
    (boundary test h lo).time ≤ h * (10+T) + 2 := by
  induction h generalizing lo with
  | zero => simp [boundary]
  | succ h ih =>
    rw [boundary, Nat.succ_mul]
    dsimp [Work.charge]
    have hi := ih (if (test (lo+2^h)).val then lo else lo+2^h)
    have ht := hT (lo+2^h)
    omega

/-- `test p a j` decides if an index below j beats pivot p by at
    least a. There are exactly 2^b choices, padded by duplicates if needed. -/
abbrev Tests := Nat → Nat → Nat → Work Bool

def TestSpec (test : Tests) (score : Nat → Nat) (b rounds : Nat) : Prop :=
  ∀ p, p < 2^b → ∀ h, h < rounds → ∀ j, j ≤ 2^b →
    ((test p (2^h) j).val = true ↔ ∃ i < j, score p + 2^h ≤ score i)

def step (test : Tests) (b h p : Nat) : Work Nat :=
  let q := test p (2^h) (2^b)
  Work.charge (10 + q.time)
    (if q.val then boundary (test p (2^h)) b 0 else ⟨p, 1⟩)

def Gap (score : Nat → Nat) (b h p : Nat) : Prop :=
  p < 2^b ∧ ∀ i, i < 2^b → score i < score p + 2^h

theorem step_gap {test : Tests} {score : Nat → Nat} {b h p rounds : Nat}
    (spec : TestSpec test score b rounds) (hr : h < rounds)
    (before : Gap score b (h+1) p) :
    Gap score b h (step test b h p).val := by
  have ht := spec p before.1 h hr
  unfold step
  dsimp [Work.charge]
  cases he : (test p (2^h) (2^b)).val with
  | false =>
    refine ⟨before.1, ?_⟩
    intro i hi
    apply Nat.lt_of_not_ge
    intro hbad
    have hx := (ht _ (Nat.le_refl _)).mpr ⟨i, hi, hbad⟩
    simp [he] at hx
  | true =>
    have h0 : (test p (2^h) 0).val = false := by
      cases hh : (test p (2^h) 0).val
      · rfl
      · obtain ⟨i, hi, _⟩ := (ht 0 (Nat.zero_le _)).mp hh
        omega
    have hx := boundary_spec (test := test p (2^h)) (lo := 0) (h := b)
      h0 (by simpa using he)
    dsimp at hx
    rw [Nat.zero_add] at hx
    let j := (boundary (test p (2^h)) b 0).val
    have hj : j < 2^b := hx.2.1
    have hne : ¬ ∃ i < j, score p + 2^h ≤ score i := by
      intro hc
      have hm := (ht j (by omega)).mpr hc
      rw [hx.2.2.1] at hm
      contradiction
    obtain ⟨x,hxj,hwin⟩ := (ht (j+1) hj).mp hx.2.2.2
    have heq : x = j := by
      have hnot : ¬ x < j := fun hjx => hne ⟨x, hjx, hwin⟩
      omega
    subst x
    refine ⟨hj, ?_⟩
    intro i hi
    change score i < score j + 2^h
    have hb := before.2 i hi
    rw [Nat.pow_succ] at hb
    omega

/-- At round h we test a jump by 2^h, proceeding down to h=0. -/
def climb (test : Tests) (b : Nat) : Nat → Nat → Work Nat
  | 0, p => ⟨p, 2⟩
  | h+1, p =>
    let q := step test b h p
    Work.charge (6 + q.time) (climb test b h q.val)

theorem climb_gap {test : Tests} {score : Nat → Nat} {b h p rounds : Nat}
    (spec : TestSpec test score b rounds) (hr : h ≤ rounds)
    (hstart : Gap score b h p) :
    Gap score b 0 (climb test b h p).val := by
  induction h generalizing p with
  | zero => exact hstart
  | succ h ih =>
    exact ih (Nat.le_of_succ_le hr) (step_gap spec hr hstart)

theorem climb_max {test : Tests} {score : Nat → Nat} {b rounds : Nat}
    (spec : TestSpec test score b rounds)
    (small : ∀ i, i < 2^b → score i < 2^rounds) :
    let u := (climb test b rounds 0).val
    u < 2^b ∧ ∀ i, i < 2^b → score i ≤ score u := by
  have h0 : Gap score b rounds 0 := ⟨Nat.pow_pos (by decide),
    fun i hi => Nat.lt_of_lt_of_le (small i hi) (Nat.le_add_left _ _)⟩
  have h := climb_gap spec (Nat.le_refl rounds) h0
  exact ⟨h.1, fun i hi => Nat.le_of_lt_succ (h.2 i hi)⟩

theorem climb_time {test : Tests} {T : Nat} (hT : ∀ p a i, (test p a i).time ≤ T)
    (b h p : Nat) : (climb test b h p).time ≤ h * (20 + T + b*(10+T)) + 2 := by
  induction h generalizing p with
  | zero => simp [climb]
  | succ h ih =>
    have hi := ih (step test b h p).val
    have ht := hT p (2^h) (2^b)
    have hs : (step test b h p).time ≤ 12 + T + b*(10+T) := by
      unfold step
      dsimp [Work.charge]
      split
      · have hb := boundary_time (hT p (2^h)) b 0
        omega
      · simp only; omega
    rw [climb, Nat.succ_mul]
    dsimp [Work.charge]
    omega

end Search
end RangeMode
