module
public import Std

@[expose] public section

/-! A finite, weighted potential proof for the eviction policy. An incidence
    of mass p is a whole (group, vertex) token, not p assumed unit steps.
    The proof allows a token to become clean while it is already live. -/
namespace Planar.Credit

def total {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x::xs => f x + total f xs

structure State (p : Nat) where
  live : Nat
  left : Nat
  clean : Bool
  fits : left ≤ live
  size : live ≤ p

def State.paid {p} (s : State p) := s.live - s.left

/-- Before cleanliness reserve the full mass, even if no token exists yet. -/
def State.reserve {p} (s : State p) := if s.clean then s.left else p

def State.potential {p} (s : State p) := s.paid + 2*s.reserve

/-- A single time step, summed over all (possibly partial) subtractions
    within the step. Proposals happen before those subtractions.
    An absent or rejected proposal has size zero. Subtraction from residual
    credit never discards a token with credit remaining. -/
structure Move (p : Nat) (a b : State p) where
  mark : Bool
  gap : Bool
  cut : Bool
  ordinary : Bool
  offer : Nat
  give : Nat
  debit : Nat
  evict : Nat
  limit : offer ≤ p
  fresh : mark = true → give = offer
  keep : mark = false → offer = a.live ∧ give = a.left
  stock : b.live + evict = offer
  bank : b.left + debit = give
  persists : a.clean = true → b.clean = true
  noHit : a.clean = true → mark = true → gap = true
  classifies : ordinary = true → b.clean = false → cut = true

namespace Move
variable {p : Nat} {a b : State p} (m : Move p a b)

def light := if m.ordinary then m.debit else 0

def extra := (if m.gap then p else 0) + (if m.cut then p else 0)

theorem paid : b.paid + m.evict ≤ a.paid + m.debit := by
  have f := a.fits
  have g := b.fits
  have s := m.stock
  have t := m.bank
  unfold State.paid
  cases h : m.mark with
  | true => have k := m.fresh h; omega
  | false => obtain ⟨k,l⟩ := m.keep h; omega

theorem funded : m.give ≤ p := by
  cases h : m.mark with
  | true => rw [m.fresh h]; exact m.limit
  | false => rw [(m.keep h).2]; exact Nat.le_trans a.fits a.size

theorem ordinary_le : m.light ≤ m.debit := by
  unfold light
  split <;> omega

theorem reserve : b.reserve + m.light ≤ a.reserve + m.extra := by
  have bank := m.bank
  have funded := m.funded
  have lightLe := m.ordinary_le
  unfold State.reserve extra
  cases h : a.clean with
  | true =>
    simp only [m.persists h, ite_true]
    cases g : m.mark with
    | true => rw [m.noHit h g, ite_eq_left rfl]; omega
    | false => have hh := (m.keep g).2; omega
  | false =>
    cases g : b.clean with
    | true => simp only [ite_true, Bool.false_eq_true, ite_false]; omega
    | false =>
      cases k : m.ordinary with
      | true =>
        simp only [m.classifies k g, ite_true, Bool.false_eq_true, ite_false]
        omega
      | false =>
        simp only [light, k, Bool.false_eq_true, ite_false]
        omega

theorem local_charge :
    b.potential + m.evict + 2*m.light ≤ a.potential + m.debit + 2*m.extra := by
  have hp := m.paid
  have hr := m.reserve
  unfold State.potential
  omega
end Move

/-- Multiple steps at one weighted position. -/
inductive History (p : Nat) : State p → State p → Type
  | nil (s) : History p s s
  | cons {a b c} (x : Move p a b) (xs : History p b c) : History p a c

structure Bill where
  removed : Nat
  spent : Nat
  ordinary : Nat
  extra : Nat
  initial : Nat

def History.bill {p : Nat} {a b : State p} : History p a b → Bill
  | .nil _ => ⟨0,0,0,0,p⟩
  | .cons x xs =>
    let n := xs.bill
    ⟨x.evict+n.removed, x.debit+n.spent, x.light+n.ordinary, x.extra+n.extra,p⟩

theorem history_charge {p : Nat} {a b : State p} (t : History p a b) :
    b.potential + t.bill.removed + 2*t.bill.ordinary ≤
    a.potential + t.bill.spent + 2*t.bill.extra := by
  induction t with
  | nil => simp [History.bill]
  | cons x xs ih =>
    have h := x.local_charge
    simp only [History.bill]
    omega

structure Record where
  mass : Nat
  start : State mass
  finish : State mass
  start_empty : start.live = 0
  seq : History mass start finish

def Record.receipt (r : Record) := r.seq.bill

theorem receipt_charge (r : Record) :
    r.receipt.removed + 2*r.receipt.ordinary ≤
      2*r.mass + r.receipt.spent + 2*r.receipt.extra := by
  have ini : r.start.potential ≤ 2*r.mass := by
    simp only [State.potential, State.paid, State.reserve, r.start_empty, Nat.zero_sub]
    have h := r.start.fits
    have k := r.start_empty
    split <;> omega
  have h := history_charge r.seq
  unfold Record.receipt
  omega

theorem combined_charge (rs : List Record) :
    total (fun r => r.receipt.removed) rs + 2 * total (fun r => r.receipt.ordinary) rs ≤
    2 * total Record.mass rs + total (fun r => r.receipt.spent) rs +
    2 * total (fun r => r.receipt.extra) rs := by
  induction rs with
  | nil => simp [total]
  | cons r rs ih =>
    have h := receipt_charge r
    simp only [total]
    omega

/-- A water-level round. Even a zero debit can remove a depleted class. -/
structure Round (limit : Nat) where
  privileged : Nat
  ordinary : Nat
  amount : Nat
  budget : privileged ≤ limit
  crowded : 2*limit < privileged + ordinary

def Round.all {limit} (r : Round limit) := (r.privileged+r.ordinary)*r.amount
def Round.light {limit} (r : Round limit) := r.ordinary*r.amount

theorem water_level {limit} (ds : List (Round limit)) :
    total Round.all ds ≤ 2*total Round.light ds := by
  induction ds with
  | nil => simp [total]
  | cons x xs ih =>
    have a := x.budget
    have b := x.crowded
    have h : x.privileged+x.ordinary ≤ 2*x.ordinary := by omega
    have k := Nat.mul_le_mul_right x.amount h
    rw [Nat.mul_assoc] at k
    simp only [total, Round.all, Round.light]
    omega

/-- The incidence-wise sum and the round-wise sum count the same debits.
    These are accounting equalities, not a hypothesis on their magnitude. -/
theorem evictions {limit} (rs : List Record) (ds : List (Round limit))
    (allCount : total (fun r => r.receipt.spent) rs = total Round.all ds)
    (ordCount : total (fun r => r.receipt.ordinary) rs = total Round.light ds) :
    total (fun r => r.receipt.removed) rs ≤
      2*total Record.mass rs + 2*total (fun r => r.receipt.extra) rs := by
  have pay := combined_charge rs
  have water := water_level ds
  omega

end Planar.Credit
