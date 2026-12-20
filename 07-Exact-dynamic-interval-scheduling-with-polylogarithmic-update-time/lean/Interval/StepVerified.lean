module

public import Interval.StepSim

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

def limit := 4096*K

/-- Full public guarantee at one prefix, together with its operational
witness and the relation to the combinatorial invariant. -/
structure Current (w : Params) (xs : Jobs τ) (a : Action τ) (budget : Nat)
    (es : List (Edit τ.T)) : Prop where
  execution : Receipt w a (run w a)
  exactAnswer : MaximumPacking xs (run w a).answer
  constantRead : query (run w a).state = ⟨.halt (run w a).answer,2,1⟩
  words : Words w.n (run w a).state
  peak : (run w a).peak ≤ limit*w.n
  pay : (run w a).work+outstanding (run w a).state ≤ budget
  localClock : (run w a).work ≤ 4096*Width.span w.n
  decode : ∃ u c, Matches w.n (run w a).state u ∧ Shape (effective w).w u.core.slots ∧
    Invariant (effective w) u xs es c

def Verified (w : Params) (xs : Jobs τ) (a : Action τ) (budget : Nat) : List (Edit τ.T) → Prop
  | [] => Current w xs a budget []
  | e::es => Current w xs a budget (e::es) ∧
    Verified w (applyEdit xs e) (.edit (run w a).state e) (budget-(run w a).work) es

variable {w : Params} {xs : Jobs τ} {a : Action τ} {r : Result (State τ)} {b m : Nat}
  {es : List (Edit τ.T)}

theorem here (u : Phys.Current w xs r b es) (words : Words w.n r.state)
    (sim : Refines w a r) (le : 4096*b ≤ m) : Current w xs a m es := by
  have := u.peak
  have := u.pay
  have := u.localClock
  have := sim.time
  have := sim.space
  refine ⟨sim.receipt,sim.answer.symm ▸ u.exactAnswer,?_,sim.state.symm ▸ words,?_,?_,?_,?_⟩
  · obtain ⟨v,t,h,_,_,_,price⟩ := sim.receipt
    rw [query_eq,price]
    rfl
  · rw [limit,Nat.mul_assoc]
    omega
  · rw [sim.state]
    omega
  · omega
  · rw [sim.state]
    exact u.decode

theorem follow (u : Phys.Verified w xs r b es) (words : Phys.AllWords w r.state es)
    (sim : Refines w a r) (le : 4096*b ≤ m) : Verified w xs a m es := by
  induction es generalizing xs a b m r with
  | nil => exact here u words sim le
  | cons e es ih =>
    have now := first u
    refine ⟨here now (fields words) sim le,?_⟩
    rw [sim.state]
    obtain ⟨_,rest⟩ := u
    obtain ⟨_,next⟩ := words
    exact ih rest next (refine_edit w r.state e (PhysBalanced now) (first rest).localClock)
      (by have := sim.time; omega)

theorem projection (u : Verified w xs a b es) :
    answerChecks (machine τ) w (limit*w.n) xs (run w a) b es := by
  induction es generalizing xs a b with
  | nil =>
    change Current w xs a b [] at u
    exact ⟨u.exactAnswer,u.peak,Nat.le_trans (Nat.le_add_right ..) u.pay⟩
  | cons e es ih =>
    obtain ⟨now,next⟩ := u
    exact ⟨now.exactAnswer,now.peak,Nat.le_trans (Nat.le_add_right ..) now.pay,ih next⟩

theorem measured (w : Params) (xs : Jobs τ) (es : List (Edit τ.T))
    (valid : Valid w.n xs) (legal : LegalStream w.n xs es) :
    Verified w xs (.start xs)
      (limit*(w.w+1)*(xs.length+1) + limit*(w.w+1)^3*es.length) es := by
  have run := Phys.measured w xs es valid legal
  exact follow run (Phys.all_words w xs es valid legal)
    (refine_start w xs (first run).localClock)
    (by simp only [RAM.budget,limit,Nat.mul_add 4096 _ _,Nat.mul_assoc]; omega)

/-- The unchanged target from CompactStream, now for the instruction driver. -/
theorem theorem4 (τ : Domain) : Compact.Target4 (machine τ) limit := by
  intro w xs es valid legal
  exact projection (measured w xs es valid legal)

end Engine
end Interval.Live
