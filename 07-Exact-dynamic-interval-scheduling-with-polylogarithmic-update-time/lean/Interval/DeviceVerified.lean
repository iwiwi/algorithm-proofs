module

public import Interval.DeviceChecked

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Device

open Storage (after entry Account Banks)

def limit := 32*Engine.limit

/-- Full public guarantee at one prefix, together with its operational
witness and the relation to the combinatorial invariant. -/
structure Current (w : Params) (xs : Jobs τ) (a : Action τ) (budget : Nat)
    (es : List (Edit τ.T)) : Prop where
  execution : Checked w a
  exactAnswer : MaximumPacking xs (run w a).answer
  constantRead : query (run w a).state = ⟨.halt (run w a).answer,2,1⟩
  words : Words w.n (run w a).state
  peak : (run w a).peak ≤ limit*w.n
  pay : (run w a).work+outstanding (run w a).state ≤ budget
  localClock : (run w a).work ≤ 32*(4096*Width.span w.n)
  decode : ∃ u c, Matches w.n (run w a).state u ∧ Shape (effective w).w u.core.slots ∧
    Invariant (effective w) u xs es c

def Verified (w : Params) (xs : Jobs τ) (a : Action τ) (budget : Nat) : List (Edit τ.T) → Prop
  | [] => Current w xs a budget []
  | e::es => Current w xs a budget (e::es) ∧
    Verified w (applyEdit xs e) (.edit (run w a).state e) (budget-(run w a).work) es

variable {w : Params} {xs : Jobs τ} {a : Action τ} {r : Result (State τ)} {b m : Nat}
  {es : List (Edit τ.T)}

theorem here (u : Engine.Current w xs a b es)
    (sim : Refines w a) (le : 32*b ≤ m) : Current w xs a m es := by
  have := u.peak
  have := u.pay
  have := u.localClock
  have := sim.time
  have := sim.space
  refine ⟨sim.exactLedger,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [sim.answer]
    exact u.exactAnswer
  · rw [sim.state,sim.answer]
    exact u.constantRead
  · rw [sim.state]
    exact u.words
  · rw [limit,Nat.mul_assoc]
    omega
  · rw [sim.state]
    omega
  · omega
  · rw [sim.state]
    exact u.decode

theorem follow (u : Engine.Verified w xs a b es)
    (ok : Host.Prepared w a) (le : 32*b ≤ m) : Verified w xs a m es := by
  induction es generalizing xs a b m with
  | nil =>
    change Engine.Current w xs a b [] at u
    exact here u (refine_call ok u.execution) le
  | cons e es ih =>
    obtain ⟨now,next⟩ := u
    have sim := refine_call ok now.execution
    refine ⟨here now sim le,?_⟩
    rw [sim.state]
    exact ih next (Host.prepared_edit now e) (by have := sim.time; omega)

theorem checks (u : Verified w xs a b es) :
    answerChecks (machine τ) w (limit*w.n) xs (run w a) b es := by
  induction es generalizing xs a b with
  | nil =>
    change Current w xs a b [] at u
    exact ⟨u.exactAnswer,u.peak,Nat.le_trans (Nat.le_add_right ..) u.pay⟩
  | cons e es ih =>
    obtain ⟨now,next⟩ := u
    exact ⟨now.exactAnswer,now.peak,Nat.le_trans (Nat.le_add_right ..) now.pay,ih next⟩

theorem verified (w : Params) (xs : Jobs τ) (es : List (Edit τ.T))
    (valid : Valid w.n xs) (legal : LegalStream w.n xs es) :
    Verified w xs (.start xs)
      (limit*(w.w+1)*(xs.length+1) + limit*(w.w+1)^3*es.length) es := by
  exact follow (Engine.measured w xs es valid legal) (Host.prepared_start w xs)
    (by simp only [limit,Nat.mul_add 32 _ _,Nat.mul_assoc]; omega)

theorem theorem4 (τ : Domain) : Compact.Target4 (machine τ) limit := by
  intro w xs es valid legal
  exact checks (verified w xs es valid legal)

end Device
end Engine
end Interval.Live
