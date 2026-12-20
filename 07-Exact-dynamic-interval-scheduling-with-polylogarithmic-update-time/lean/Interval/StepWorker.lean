module

public import Interval.StepRun

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

/-- Inputs of one public operation. The capacity is fixed separately.
There is no trace, budget, future edit or execution certificate here. -/
inductive Action (τ : Domain) where
  | start (xs : Jobs τ)
  | edit (s : State τ) (e : Edit τ.T)

def Action.req (w : Params) : Action τ → Req τ .finished
  | .start xs => .init w xs
  | .edit s e => .edit w s e

def Action.prior : Action τ → Nat
  | .start _ => 0
  | .edit s _ => Phys.host s.ctl

def Action.old : Action τ → Nat
  | .start _ => 0
  | .edit s _ => s.mem.length

def Action.input : Action τ → Nat
  | .start xs => xs.length
  | .edit _ _ => 1

/-- A finite loop bound, independent of history length. -/
def clock (n : Nat) := 256*Width.span n

def observed (w : Params) (a : Action τ) : Reading τ .finished :=
  execute (program τ) (clock w.n) (a.req w)

def footprint (v : Done τ) := v.state.mem.length + v.dropped
def retired (v : Done τ) := if v.retireHost then Phys.host v.middle else 0

/-- Work and peak are external observations. In addition to every local
step, charge writes, released cells, the entire retired host at epoch
change and a separate two-step query. Peak includes simultaneous
versions and all live buffers, with a conservative uniform record size. -/
def charge (w : Params) (a : Action τ) (v : Done τ) (t h : Nat) : Result (State τ) :=
  let high := footprint v
  let fixed := Model.fixed (effective w) a.input a.prior (Phys.host v.middle) (Phys.host v.state.ctl)
  ⟨v.state,v.state.cached,t + (high-a.old) + v.dropped + retired v + 2,4096*(high+h+fixed)⟩

def emptyState (τ : Domain) : State τ := ⟨[],⟨.empty,.nil,.nil⟩,0,0,0,0⟩

/-- Timeouts are impossible on valid inputs, even for the empty history.
The explicit fallback makes the interpreter a total function. -/
def run (w : Params) (a : Action τ) : Result (State τ) :=
  let x := observed w a
  match x.stop with
  | .halt v => charge w a v x.steps x.high
  | .live .. => ⟨emptyState τ,0,x.steps,x.high⟩

def start (w : Params) (xs : Jobs τ) := run w (.start xs)
def edit (w : Params) (s : State τ) (e : Edit τ.T) := run w (.edit s e)
def query (s : State τ) := execute (program τ) 2 (.query s)
def machine (τ : Domain) : Machine (State τ) τ.T := ⟨start,edit⟩

theorem query_eq (s : State τ) : query s = ⟨.halt s.cached,2,1⟩ :=
  (query_ok s).execute (Nat.le_refl _)

/-- The same state, number of steps and scratch maximum occur in the
small-step relation, driver and resource formula. -/
def Receipt (w : Params) (a : Action τ) (r : Result (State τ)) : Prop :=
  ∃ (v : Done τ) (t h : Nat), t ≤ clock w.n ∧
    Steps (program τ) (.live (.go (a.req w)) .empty) (.halt v) t h ∧
    observed w a = ⟨.halt v,t,h⟩ ∧ r = charge w a v t h

structure Refines (w : Params) (a : Action τ) (r : Result (State τ)) : Prop where
  receipt : Receipt w a (run w a)
  state : (run w a).state = r.state
  answer : (run w a).answer = r.answer
  time : (run w a).work ≤ 4096*r.work
  space : (run w a).peak ≤ 4096*r.peak

theorem refine_run {w : Params} {a : Action τ} {z : Publication τ}
    {mid : Ctl τ} {drop : Bool}
    (go : Fires (a.req w) (report z mid drop) (256*z.code.time) (128*z.code.high))
    (localTime : z.code.time ≤ Width.span w.n) :
    Refines w a (Phys.measure (effective w) a.old a.input a.prior (Phys.host mid)
      (if drop then Phys.host mid else 0) z) := by
  obtain ⟨t,h,trip,bt,bh⟩ := go
  have steps := trip.steps (Stack.empty (r:=.finished))
  simp only [delivered,Stack.space,Nat.add_zero] at steps
  have enough : t ≤ clock w.n := Nat.le_trans bt (Nat.mul_le_mul_left 256 localTime)
  have endAt : observed w a = ⟨.halt (report z mid drop),t,h⟩ := trip.execute enough
  have ok : run w a = charge w a (report z mid drop) t h := by
    simp only [run,endAt]
  have pos : 1 ≤ t := by cases trip; omega
  refine ⟨⟨_,_,_,enough,steps,endAt,ok⟩,?_,?_,?_,?_⟩
  · rw [ok]; rfl
  · rw [ok]; rfl
  · simp only [ok,charge,footprint,retired,report,Phys.measure]
    omega
  · simp only [ok,charge,footprint,report,Phys.measure]
    omega

end Engine
end Interval.Live
