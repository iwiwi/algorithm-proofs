module

public import Interval.LayoutLedger

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Layout

open Storage (entry after Banks)

/-- All addresses can be reserved once. Initializing unused addresses
is unnecessary. The separate observation of occupied space uses the
actual peak across all instructions and all operation boundaries. -/
structure Fixed (n : Nat) : Prop where
  size : words n = 8*Device.limit*n
  capacity : words n < 2^Registers.bits n
  valid : ∀ p : Location n, address p < words n
  injective : ∀ p q : Location n, address p = address q → p = q
  handles : n ≤ blocks n

theorem fixed (n : Nat) (pos : 0 < n) : Fixed n :=
  ⟨rfl,fit n pos,address_bound,fun _ _ eq => separate eq,by unfold blocks K; omega⟩

def budget (n m t : Nat) :=
  Device.limit*(n.log2+2)*(m+1) + Device.limit*(n.log2+2)^3*t

/-- No auxiliary premises. The final inequality
compares total work to its budget. Total work counts every dispatcher and return, all allocations, all
releases including final shutdown, and all constant-time reads. -/
theorem scheduler (n : Nat) (pos : 0 < n) (xs : Jobs τ) (es : List (Edit τ.T))
    (valid : Valid n xs) (legal : LegalStream n xs es) :
    let w := Eval.byCapacity n pos
    let b := budget n xs.length es.length
    let r := Device.start w xs
    let u := Device.usage w r es
    let counters := totals w (.start xs) es
    Fixed n ∧ Registers.Arithmetic (Registers.scale w (Registers.canonical n pos)) ∧
    Registers.span n < 2^Registers.bits n ∧
    Device.Verified w xs (.start xs) b es ∧
    answerChecks (Device.machine τ) w (Device.limit*n) xs r b es ∧
    Run w (.start xs) (Registers.canonical n pos) es ∧
    u.peak ≤ Device.limit*n ∧
    counters.acquired = counters.released + u.disposal ∧
    counters.steps + 2*counters.acquired + 2*(es.length+1) = u.work + u.disposal ∧
    u.work + u.disposal ≤ b := by
  obtain ⟨z,a,cost,peak,hist,num,bit⟩ := Registers.deterministic n pos xs es valid legal
  have checked := run z hist
  obtain ⟨conserve,equality⟩ := balanced checked
  refine ⟨fixed n pos,num,bit,z,a,checked,peak,?_,?_,cost⟩
  all_goals simp only [Action.old,Action.prior,Device.start,Nat.zero_add] at conserve equality ⊢
  all_goals omega

end Layout
end Engine
end Interval.Live
