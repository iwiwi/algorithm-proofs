module

public import Interval.LayoutPools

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

/-- Non-executing observer of the profile. Count every reservation,
including scratch, and the releases made before returning. -/
structure Tally where
  steps : Nat
  acquired : Nat
  released : Nat

def Tally.add (a b : Tally) : Tally :=
  ⟨a.steps+b.steps,a.acquired+b.acquired,a.released+b.released⟩

def tally (w : Params) (a : Action τ) : Tally :=
  match Device.inspect w a with
  | (.live ..,_) => ⟨0,0,0⟩
  | (.halt v,m) => ⟨m.steps,footprint v-a.old + m.made + m.acquired,
      v.dropped + retired v + m.cleared + m.released⟩

def totals (w : Params) (a : Action τ) : List (Edit τ.T) → Tally
  | [] => tally w a
  | e::es => (tally w a).add (totals w (.edit (Device.run w a).state e) es)

variable {w : Params} {a : Action τ} {v : Done τ} {c : Banks τ} {t h d : Nat}

theorem equation (l : Device.Ledger w a v c t h d) :
    let r := Device.run w a
    let z := tally w a
    z.steps = t ∧
    a.old + a.prior + z.acquired = Phys.outstanding r.state + z.released ∧
    r.work = z.steps + z.acquired + z.released + 2 := by
  have mem : footprint v = a.old+d := l.writes.symm
  have := l.writes
  have := l.hosts
  have := l.leases
  simp only [tally,l.meter,Device.expected,mem,l.state,l.work,Phys.outstanding,Nat.add_sub_cancel_left]
  refine ⟨trivial,?_,?_⟩ <;> omega

/-- The witnessing banks, register limits, ledger and fixed storage
reservation refer to the same operation and the same time indices. -/
def Paid (w : Params) (a : Action τ) (tight : Narrow w) : Prop :=
  ∃ v c t h d, Device.Ledger w a v c t h d ∧ Pools w a v c t ∧
    (∀ i, i ≤ t → Registers.At w a tight i)

def Run (w : Params) (a : Action τ) (tight : Narrow w) : List (Edit τ.T) → Prop
  | [] => Paid w a tight
  | e::es => Paid w a tight ∧ Run w (.edit (Device.run w a).state e) tight es

variable {tight : Narrow w} {es : List (Edit τ.T)} {xs : Jobs τ} {b : Nat}

theorem paid (z : Device.Current w xs a b es) (call : Registers.Call w a tight) :
    Paid w a tight := by
  obtain ⟨v,c,t,h,d,l,_,_,_,r⟩ := call
  exact ⟨v,c,t,h,d,l,fits_call z.peak l,r⟩

theorem run (z : Device.Verified w xs a b es) (hist : Registers.History w a tight es) :
    Run w a tight es := by
  induction es generalizing xs a b with
  | nil => exact paid z hist
  | cons e es ih => exact ⟨paid z.1 hist.1,ih z.2 hist.2⟩

/-- Counts telescope across arbitrary many changes of banks and epochs.
Every scratch lease, abandoned host and expired bank is charged. -/
theorem balanced (z : Run w a tight es) :
    let x := totals w a es
    let u := Device.usage w (Device.run w a) es
    a.old + a.prior + x.acquired = x.released + u.disposal ∧
    u.work = x.steps + x.acquired + x.released + 2*(es.length+1) := by
  induction es generalizing a with
  | nil =>
    obtain ⟨_,_,_,_,_,l,_,_⟩ := z
    obtain ⟨_,counts,work⟩ := equation l
    simp only [totals,Device.usage,List.length_nil]
    omega
  | cons e es ih =>
    obtain ⟨⟨_,_,_,_,_,l,_,_⟩,tail⟩ := z
    obtain ⟨_,counts,work⟩ := equation l
    obtain ⟨next,extra⟩ := ih tail
    simp only [totals,Tally.add,Device.usage,List.length_cons,Device.edit,
      Phys.outstanding,Action.old,Action.prior] at counts next ⊢
    omega

end Layout
end Engine
end Interval.Live
