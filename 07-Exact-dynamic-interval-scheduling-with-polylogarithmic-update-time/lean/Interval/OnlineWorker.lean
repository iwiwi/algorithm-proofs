module

public import Interval.OnlineRequests

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Online

/-- Ephemeral, online public state. No job list, remaining sequence
or ledger is an input to the next operation. -/
structure Server (τ : Domain) where
  pool : PoolState
  core : State τ

structure Reply (τ : Domain) where
  server : Server τ
  handle : Option Nat
  answer : Nat
  work : Nat
  peak : Nat

def read (s : Server τ) := Engine.query s.core

/-- Include the label pass, a call and return, with all input jobs
and the label stack counted even during execution of the core. -/
def start (w : Params) (data : List (Span τ)) : Reply τ :=
  let z := loadJobs 0 data
  let r := Device.start w z.jobs
  ⟨⟨initPool data,r.state⟩,none,r.answer,z.steps+2+r.work,
    4096*(8+data.length+z.high+z.jobs.length)+r.peak⟩

def transfer : PoolState → Request τ → Nat
  | ⟨_,[]⟩,.insert _ => 0
  | _,_ => 1

/-- One dispatch, at most one list allocation or release, one return.
The free list and both the before and after records are charged.
The remaining operations are on the measured instruction worker. -/
def edit (w : Params) (s : Server τ) (e : Request τ) : Reply τ :=
  let z := ticket s.pool e
  let r := Device.edit w s.core z.edit
  ⟨⟨z.pool,r.state⟩,z.handle,r.answer,2+transfer s.pool e+r.work,
    4096*(8+s.pool.free.length)+r.peak⟩

def disposal (s : Server τ) := Phys.outstanding s.core + s.pool.free.length

def usage (w : Params) (r : Reply τ) : List (Request τ) → Phys.Usage
  | [] => ⟨r.work,r.peak,disposal r.server⟩
  | e::es =>
    let u := usage w (edit w r.server e) es
    ⟨r.work+u.work,max r.peak u.peak,u.disposal⟩

structure Snapshot (n : Nat) (xs : Jobs τ) (q : Reply τ) : Prop where
  keys : Registry (τ:=τ) n q.server.pool xs
  optimum : MaximumPacking xs q.answer
  cached : read q.server = ⟨.halt q.answer,2,1⟩
  storage : q.peak ≤ Layout.words n

def Checks (w : Params) (xs : Jobs τ) (q : Reply τ) : List (Request τ) → Prop
  | [] => Snapshot w.n xs q
  | e::es =>
    let z := edit w q.server e
    Snapshot w.n xs q ∧ Allowed w.n xs e ∧ Response w.n xs e z.handle ∧
      Checks w (update xs e z.handle) z es

/-- Link the entire public run to the exact physical profiles, including
the same released banks and the operands of each internal instruction. -/
def Driven (w : Params) (tight : Narrow w) (a : Engine.Action τ)
    (q : Reply τ) : List (Request τ) → Prop
  | [] => Layout.Paid w a tight ∧ q.server.core = (Device.run w a).state
  | e::es =>
    let z := ticket q.server.pool e
    Layout.Paid w a tight ∧ q.server.core = (Device.run w a).state ∧
      Driven w tight (.edit q.server.core z.edit) (edit w q.server e) es

end Online
end Engine
end Interval.Live
