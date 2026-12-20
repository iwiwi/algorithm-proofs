module

public import Interval.RegisterMeter

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Registers

open Storage (after entry Account Banks Sees Pathway valid)

/-- A uniform scalar layout for the comparison RAM. The largest
persistent scalar bound is cap. The transient count in an assembly
record may be twice cap. Word addresses include the block offset. -/
def bits (n : Nat) := 117 + 4*(n.log2+1)
def span (n : Nat) := 1048576 * ceiling n

theorem binary (n : Nat) : span n < 2^bits n := by
  rw [bits,show 117 + 4*(n.log2+1) = 20 + (97+4*(n.log2+1)) by omega,Nat.pow_add]
  exact Nat.mul_lt_mul_of_pos_left (ceiling_bound n) (by decide : 0 < 1048576)

/-- Space for intermediate additions, maxima, balance tests, cursor
updates and physical offsets. Neither endpoint values nor the sum over
an unbounded run is ever encoded in these counters. -/
structure Arithmetic (σ : Scale) : Prop where
  shift : ∀ d, d ≤ σ.bits → 2^d ≤ σ.cap
  fuelBound : ∀ w, Param σ w → fuel w ≤ σ.cap
  renew : ∀ w, Param σ w → capacity w ≤ σ.cap
  intermediate : ∀ i, i ≤ 2*σ.cap → 16*(i+16) ≤ 1048576*σ.cap
  sums : ∀ i j, i ≤ 2*σ.cap → j ≤ 2*σ.cap → 2*i+2*j+16 ≤ 1048576*σ.cap
  addressing : ∀ i j, i ≤ 2*σ.cap → j < 4096 → 4096*i+j ≤ 1048576*σ.cap

theorem arith (σ : Scale) : Arithmetic σ := by
  have := σ.lit
  constructor
  · intro d le
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) le) σ.pow
  · intro w p
    rw [fuel,p.1]
    exact σ.room
  · intro w p
    rw [capacity,stackCap,p.1]
    exact σ.budget
  all_goals intros; omega

structure At (w : Params) (a : Action τ) (tight : Narrow w) (i : Nat) : Prop where
  step : (observedAt w a i).1 = after (entry w a) i
  operands : FieldCheck (scale w tight) (observedAt w a i).1
  meter : MeterFit (ceiling w.n) (observedAt w a i).2

def Call (w : Params) (a : Action τ) (tight : Narrow w) : Prop :=
  ∃ v c t h d, Device.Ledger w a v c t h d ∧
    Device.execute w a = .halt v ∧
    (Device.run w a).work ≤ ceiling w.n ∧ (Device.run w a).peak ≤ ceiling w.n ∧
    (∀ i, i ≤ t → At w a tight i)

variable {w : Params} {a : Action τ} {xs : Jobs τ} {b : Nat}
   {c : Banks τ} {v : Done τ} {t h d i : Nat} {es : List (Edit τ.T)}

theorem call (tight : Narrow w) (r : Ready w a) (cur : Device.Current w xs a b es) :
    Call w a tight := by
  obtain ⟨v,c,t,h,d,l⟩ := cur.execution
  refine ⟨v,c,t,h,d,l,l.driver,cur.localClock,call_bound cur,?_⟩
  intro i le
  have eq : (observedAt w a i).1 = after (entry w a) i :=
    congrArg Prod.fst (as_expected l le).1
  exact ⟨eq,by rw [eq]; exact safe tight r cur l le,fits_meter cur l le⟩

end Registers
end Engine
end Interval.Live
