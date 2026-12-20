module

public import Interval.PhysEpoch

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Width
open OrderedKeys (Token Tree Slots finish)
variable {τ : Domain}

namespace Phys

/-- Entire online state. No frame, search page, transition function,
endpoint universe, future edit or proof is supplied to the worker. -/
structure State (τ : Domain) where
  mem : Heap τ
  ctl : Control τ
  age : Nat
  seed : Nat
  delta : Nat
  cached : Nat

def query (s : State τ) := output s.cached

def outstanding (s : State τ) := s.mem.length + host s.ctl

/-- dropped and code are observations for accounting. The state
is the sole output needed by a later call. -/
structure Publication (τ : Domain) where
  state : State τ
  dropped : Nat
  code : Trace

def answer (p : Operation τ) (age seed delta dropped : Nat) : Publication τ :=
  let a := readCount p.mem p.value.out.stack
  ⟨⟨p.mem,p.value.out,age,seed,delta,a.value⟩,dropped,call a.code⟩

def wrap (y : Publication τ) (before : Trace) : Publication τ :=
  ⟨y.state,y.dropped,call (before ⋄ y.code)⟩

def install (p : Operation τ) (a dropped : Nat) :=
  wrap (answer p a p.value.heap 0 dropped) p.code

def settle (w : Params) (s : State τ) (v : Operation τ) : Publication τ :=
  let a := s.age+1
  let delta := s.delta+v.value.heap
  if a < w.n then
    if delta < capacity w then answer v a s.seed delta 0
    else install (refreshing v.mem v.value.out) a v.mem.length
  else install (resetting w v.mem v.value.out) 0 v.mem.length

def present (v : Operation τ) (p : Proc Params) : Publication τ :=
  wrap (install v 0 0) p.code

def publish (w : Params) (s : State τ) (v : Operation τ) (p : Proc Params) : Publication τ :=
  let y := settle w s v
  ⟨y.state,y.dropped,call (p.code ⋄ v.code ⋄ y.code)⟩

/-- Time is control visits plus new writes, all dropped slots and
the size of any retired host. Peak sums both arenas, all live scratch
and all three host versions. Only accounting observes host size. -/
def measure (w : Params) (old incoming prior middle retired : Nat)
    (z : Publication τ) : Result (State τ) :=
  let high := z.state.mem.length + z.dropped
  let writes := high - old
  let fixed := Model.fixed w incoming prior middle (host z.state.ctl)
  ⟨z.state,z.state.cached,z.code.time+writes+z.dropped+retired,
    128*high+256*(z.code.high+fixed)⟩

def start (w : Params) (xs : Pool τ.T) : Result (State τ) :=
  let p := param w
  let v := opening p.value xs
  measure p.value 0 xs.length 0 (host v.value.out) 0 (present v p)

def edit (w : Params) (s : State τ) (e : Edit τ.T) : Result (State τ) :=
  let p := param w
  let v := staging p.value s.mem s.ctl e
  let middle := host v.value.out
  let retired := if s.age+1 < p.value.n then 0 else middle
  measure p.value s.mem.length 1 (host s.ctl) middle retired (publish p.value s v p)

def machine (τ : Domain) : Machine (State τ) τ.T := ⟨start,edit⟩

end Phys
end Interval.Live
