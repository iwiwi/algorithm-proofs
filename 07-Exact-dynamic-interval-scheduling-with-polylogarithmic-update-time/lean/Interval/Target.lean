module

public import Interval.Spec

@[expose] public section

/-!
An explicit interface for the main result. The bound is a predicate on a
particular costed implementation, not an existence claim over cost functions.
Work includes the answer. Peak includes temporary storage and old versions.
The coordinate bit parameter is independent of the capacity.
-/
namespace Interval

structure Params where
  n : Nat
  w : Nat
  pos : 0 < n
  fits : n ≤ 2^w

def Bounded (p : Params) (s : Pool) : Prop := ∀ j ∈ s, j.r < 2^p.w

def Allowed (p : Params) (s : Pool) (e : Edit) : Prop :=
  Legal p.n s e ∧ match e with
    | .put j => j.r < 2^p.w
    | .del _ => True

def Stream (p : Params) (s : Pool) : List Edit → Prop
  | [] => True
  | e :: es => Allowed p s e ∧ Stream p (applyEdit s e) es

theorem bounded_edit {p : Params} {s : Pool} {e : Edit} (h : Bounded p s)
    (a : Allowed p s e) : Bounded p (applyEdit s e) := by
  intro j hj
  cases e with
  | put i =>
    rcases List.mem_cons.mp hj with rfl | m
    · exact a.2
    · exact h j m
  | del k => exact h j (List.mem_filter.mp hj).1

structure Result (S : Type) where
  state : S
  answer : Nat
  work : Nat
  peak : Nat

structure Machine (S : Type) (α : Type := Nat) [LT α] where
  init : Params → Pool α → Result S
  step : Params → S → Edit α → Result S

/-- This checks all intermediate answers even on streams ending in deletion. -/
def Checks {S} (m : Machine S) (p : Params) (space : Nat) (s : Pool)
    (r : Result S) (budget : Nat) : List Edit → Prop
  | [] => Optimal s 0 r.answer ∧ r.peak ≤ space ∧ r.work ≤ budget
  | e :: es => Optimal s 0 r.answer ∧ r.peak ≤ space ∧ r.work ≤ budget ∧
      Checks m p space (applyEdit s e) (m.step p r.state e) (budget - r.work) es

/-- Target for a deterministic online structure. For w = O(log n), a fixed
C and k give the desired strict exponent saving, with an arbitrary initial
pool, preprocessing proportional to its size up to logarithms, and peak space
near-linear in capacity. -/
def Target {S} (m : Machine S) (C k : Nat) : Prop :=
  ∀ (p : Params) (s : Pool) (es : List Edit),
    Valid p.n s → Bounded p s → Stream p s es →
    Checks m p (C * (p.w + 1)^k * (p.n + 1)) s (m.init p s)
      (C * (p.w + 1)^k * (1 + s.length + es.length)) es

/-- Local obligations with an explicit nonnegative reserve in the invariant. -/
structure Amortized {S} (m : Machine S) (C k : Nat) where
  inv : Params → Pool → S → Nat → Prop
  init : ∀ p s, Valid p.n s → Bounded p s →
    let r := m.init p s
    Optimal s 0 r.answer ∧ r.peak ≤ C * (p.w + 1)^k * (p.n + 1) ∧
    ∃ credit, inv p s r.state credit ∧ r.work + credit ≤ C * (p.w + 1)^k * (1 + s.length)
  step : ∀ p s st credit e, inv p s st credit → Allowed p s e →
    let r := m.step p st e
    Optimal (applyEdit s e) 0 r.answer ∧ r.peak ≤ C * (p.w + 1)^k * (p.n + 1) ∧
    ∃ next, inv p (applyEdit s e) r.state next ∧ r.work + next ≤ C * (p.w + 1)^k + credit

theorem Amortized.target {S} {m : Machine S} {C k : Nat} (cert : Amortized m C k) :
    Target m C k := by
  intro p s es valid bounds trace
  let time := C * (p.w + 1)^k
  let space := time * (p.n + 1)
  have go (s : Pool) (r : Result S) (credit budget : Nat) (es : List Edit)
      (hi : cert.inv p s r.state credit) (ok : Optimal s 0 r.answer)
      (mem : r.peak ≤ space) (hs : Stream p s es)
      (pay : r.work + credit + time * es.length ≤ budget) :
      Checks m p space s r budget es := by
    induction es generalizing s r credit budget with
    | nil => exact ⟨ok, mem, by omega⟩
    | cons e es ih =>
      obtain ⟨allowed, more⟩ := hs
      obtain ⟨ok', mem', next, hi', cost⟩ := cert.step p s r.state credit e hi allowed
      change _ + next ≤ time + credit at cost
      simp only [List.length_cons, Nat.mul_succ] at pay
      exact ⟨ok, mem, by omega, ih _ _ _ _ hi' ok' mem' more (by omega)⟩
  obtain ⟨ok, mem, credit, hi, pay⟩ := cert.init p s valid bounds
  apply go s _ credit _ es hi ok mem trace
  rw [Nat.mul_add]
  exact Nat.add_le_add_right pay _

end Interval
