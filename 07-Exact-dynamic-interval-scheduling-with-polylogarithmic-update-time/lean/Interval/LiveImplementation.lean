module

public import Interval.LiveUpdateEval

@[expose] public section

namespace Interval.Live
open Direct
open OrderedKeys (LegalStream)
variable {τ : Domain}

namespace Model
open Eval

/- The view is the mathematical decoding. Its frame trees name the
objects stored in the finite array. There is only one physical pointer
to the stack. The spatial tree and handle trie are owned exclusively. -/
structure State (τ : Domain) where
  view : Store τ
  array : RAM.Resident view

def outstanding (s : State τ) :=
  s.array.cells.length + outsideCore s.view.core

def query (s : State τ) := quick s.view

def fixed (w : Params) (incoming prior middle final : Nat) :=
  32 + 2*line w + incoming + prior + middle + final

/-- In this semantics all persistent arena cells cost 128 words.
Temporary blocks, spatial and handle records are padded to 256.
Charge cell writes and disposal in addition to local code visits.
Tags, endpoint references and job triples are inline. -/
def accountFor {h : RAM.Heap τ} {w : Params} {v : Transaction τ}
    {cap : RAM.Room} {r : Result (Store τ)}
    (cycle : RAM.Cycle h w v cap r) (prog : Proc (Answer τ))
    (incoming prior release : Nat) : Result (State τ) :=
  let remaining := outsideCore r.state.core
  let static := fixed w incoming prior (outsideCore v.core) remaining
  ⟨⟨r.state,cycle.final⟩,prog.value.2,
    prog.code.time+cycle.writes+cycle.freed+release,
    128*cycle.high+256*(prog.code.high+static)⟩

def start (w : Params) (xs : Pool τ.T) : Result (State τ) :=
  accountFor (RAM.init (effective w) xs) (enter w xs) xs.length 0 0

def edit (w : Params) (s : State τ) (e : Edit τ.T) : Result (State τ) :=
  accountFor (RAM.step (effective w) s.array e) (update w s.view e) 1
    (outsideCore s.view.core) (oldHost (effective w) s.view e)

def machine (τ : Domain) : Machine (State τ) τ.T :=
  ⟨start,edit⟩

variable {h : RAM.Heap τ} {w : Params} {v : Transaction τ}
  {cap : RAM.Room} {r : Result (Store τ)} {p : Proc (Answer τ)}
  {incoming prior release : Nat}

structure Realizes (y : Result (State τ)) (r : Result (Store τ))
    (before : Nat) : Prop where
  view : y.state.view = r.state
  output : y.answer = r.answer
  time : y.work+outstanding y.state ≤ before+22*r.work
  space : y.peak ≤ r.peak

theorem local_bound (cycle : RAM.Cycle h w v cap r)
    (exec : Evaluates w p r cap)
    (inbound : incoming ≤ w.n) (first : prior ≤ hostCap w)
    (middle : outsideCore v.core ≤ hostCap w)
    (last : outsideCore r.state.core ≤ hostCap w)
    (host : outsideCore r.state.core+release ≤ prior+r.work) :
    Realizes (accountFor cycle p incoming prior release) r (h.length+prior) := by
  obtain ⟨e,t,g⟩ := exec
  obtain ⟨sum,pay⟩ := cycle.conservation
  refine ⟨rfl,congrArg Prod.snd e,?_,?_⟩
  · simp only [accountFor,outstanding]
    omega
  · apply Nat.le_trans _ cycle.bounded
    simp only [accountFor,RAM.Cycle.occupied,allowance,extra,localSpace,fuel,hostCap,
      fixed,outside] at *
    omega

theorem host_live {s : Store τ} {xs : Pool τ.T} {es : List (Edit τ.T)} {a : Nat}
    (i : Invariant w s xs es a) (shape : Shape w.w s.core.slots) :
    outsideCore s.core ≤ hostCap w := by
  obtain ⟨_,_,_,_,active,_⟩ := i.ledger
  exact host_bound active (Nat.le_of_lt i.young) shape

theorem start_ok (w : Params) (xs : Pool τ.T) (valid : Valid w.n xs) :
    Realizes (start w xs) (openStore (effective w) xs) 0 := by
  obtain ⟨_,_,_,_,i,_⟩ := openStore_ok (effective_ok w).1 valid []
  have host := host_live i (shape_init _ _)
  refine local_bound _ (enter_ok w xs valid.2.1) valid.2.1 (Nat.zero_le _) host host ?_
  have := host_init (effective w) xs
  simp only [openStore,finishResult]; omega

theorem edit_ok {s : State τ} {xs : Pool τ.T} {es : List (Edit τ.T)}
    {e : Edit τ.T} {a : Nat}
    (i : Invariant (effective w) s.view xs (e::es) a)
    (shape : Shape (effective w).w s.view.core.slots) (legal : Legal w.n xs e) :
    Realizes (edit w s e) (advance (effective w) s.view e) (outstanding s) := by
  obtain ⟨_,_,_,_,after,_⟩ := advance_ok (effective_ok w).1 i legal
  refine local_bound _ (update_ok i legal) w.pos (host_live i shape) ?_
    (host_live after (shape_edit shape e)) (host_step i shape e)
  obtain ⟨_,_,world,plan,active,_⟩ := i.ledger
  obtain ⟨_,_,_,mid,_⟩ :=
    Live.stage_ok world (effective_ok w).1 active i.young legal (plan.next i.young).1
  exact host_bound mid i.young (shape_stage shape e).1

end Model
end Interval.Live
