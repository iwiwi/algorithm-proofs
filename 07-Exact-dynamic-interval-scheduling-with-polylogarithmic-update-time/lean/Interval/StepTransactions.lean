module

public import Interval.StepHost

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

def parameters (w : Params) (d : Nat) : Params :=
  if fit : w.n ≤ 2^d then ⟨w.n,d,w.pos,fit⟩ else w

def finishWith (u : Built τ (Packet (Ctl τ))) (age seed delta dropped : Nat)
    (mid : Ctl τ) (retired : Bool) : Instr τ .finished :=
  .push (.read u.mem u.value.out.stack)
    (.finish u.mem u.value.out age seed delta dropped mid retired)

def op_stage (w : Params) (h : Heap τ) (s : Ctl τ) (e : Edit τ.T) :
    Instr τ .operation :=
  match e with
  | .put i => .push (.route w s.tree s.slots i) (.routed w h s.stack i)
  | .del k => .push (.lookup s.slots w.w k) (.located w h s)

def op_build (w : Params) (xs : Jobs τ) :
    Instr τ .operation :=
  .push (.setup w xs) (.setup w xs)

def op_reset (w : Params) (g : Heap τ) (u : Ctl τ) :
    Instr τ .operation :=
  .push (.collect g (g.length+1) u.stack) (.reset w)

def op_refresh (g : Heap τ) (u : Ctl τ) :
    Instr τ .operation :=
  .push (.evacuate u.tree g [] (g.length+1) u.stack) (.refresh u.tree u.slots)

def op_width (n : Nat) (d : Nat) :
    Instr τ .depth :=
  match d with
  | 0 => .ret 0
  | d+1 =>
    if n = 0 then .ret 0
    else .push (.width (n/2) d) .width

def op_read (h : Heap τ) (p : Ptr τ) :
    Instr τ .number :=
  let s := Phys.current h p
  .push (.observe h (s.page h) s.starts .bot) .report

def op_init (w : Params) (xs : Jobs τ) :
    Instr τ .finished :=
  .push (.width w.n w.w) (.started w xs)

def op_edit (w : Params) (s : Phys.State τ) (e : Edit τ.T) :
    Instr τ .finished :=
  .push (.width w.n w.w) (.staged w s e)

def op_query (s : Phys.State τ) :
    Instr τ .number :=
  .ret s.cached

def k_routed (w : Params) (h : Heap τ) (p : Ptr τ) (i : J τ) (out : Payload τ .routed) :
    Instr τ .operation :=
  .push (.reframe w out.2.1 out.1 h (h.length+1) p) (.ready w out.1 out.2.2 [i] out.2.1)

def k_located (w : Params) (h : Heap τ) (c : Ctl τ) (out : Payload τ .item) :
    Instr τ .operation :=
  match out with
  | none => .ret ⟨h,⟨c,0⟩⟩
  | some i => .push (.assign c.slots none w.w i.key) (.removed w c.tree h c.stack i)

def k_removed (w : Params) (t : Tree τ) (h : Heap τ) (p : Ptr τ) (i : J τ) (out : Payload τ .slots) :
    Instr τ .operation :=
  .push (.pop w t i h (h.length+1) p) (.ready w t out [] [])

def k_ready (w : Params) (t : Tree τ) (s : Slots τ) (xs : Jobs τ) (_path : Path) (out : Payload τ .stack) :
    Instr τ .operation :=
  let d := out.value.heap
  .push (.carry w t out.mem 0 xs (out.mem.length+1) out.value.out) (.final t s d)

def k_final (t : Tree τ) (s : Slots τ) (d : Nat) (out : Payload τ .stack) :
    Instr τ .operation :=
  .ret ⟨out.mem,⟨⟨t,out.value.out,s⟩,d+out.value.heap⟩⟩

def k_setup (w : Params) (xs : Jobs τ) (out : Payload τ .setup) :
    Instr τ .operation :=
  .push (.construct w none out.1 [] xs (.empty _)) (.opened out.1 out.2 (w.w+1))

def k_opened (t : Tree τ) (s : Slots τ) (rank : Nat) (out : Payload τ .region) :
    Instr τ .operation :=
  let m := Phys.save out.mem rank out.value.out .nil
  .ret ⟨m.mem,⟨⟨t,m.value,s⟩,1+out.value.heap⟩⟩

def k_reset (w : Params) (out : Payload τ .jobs) :
    Instr τ .operation :=
  .go (.build w out)

def k_refresh (t : Tree τ) (s : Slots τ) (out : Payload τ .stack) :
    Instr τ .operation :=
  .ret ⟨out.mem,⟨⟨t,out.value.out,s⟩,out.value.heap⟩⟩

def k_width (out : Payload τ .depth) :
    Instr τ .depth :=
  .ret (out+1)

def k_report (out : Payload τ .value) :
    Instr τ .number :=
  .ret out.count

def k_started (w : Params) (xs : Jobs τ) (out : Payload τ .depth) :
    Instr τ .finished :=
  .push (.build (parameters w out) xs) .start

def k_staged (w : Params) (s : Phys.State τ) (e : Edit τ.T) (out : Payload τ .depth) :
    Instr τ .finished :=
  let u := parameters w out
  .push (.stage u s.mem s.ctl e) (.settle u s.age s.seed s.delta)

def k_start (out : Payload τ .operation) :
    Instr τ .finished :=
  finishWith out 0 out.value.heap 0 0 out.value.out false

def k_settle (w : Params) (age : Nat) (seed : Nat) (delta : Nat) (out : Payload τ .operation) :
    Instr τ .finished :=
  let a := age+1
  let d := delta+out.value.heap
  if a < w.n then
    if d < capacity w then finishWith out a seed d 0 out.value.out false
    else .push (.refresh out.mem out.value.out) (.install a out.mem.length out.value.out false)
  else .push (.reset w out.mem out.value.out) (.install 0 out.mem.length out.value.out true)

def k_install (age : Nat) (dropped : Nat) (mid : Ctl τ) (retired : Bool) (out : Payload τ .operation) :
    Instr τ .finished :=
  finishWith out age out.value.heap 0 dropped mid retired

def k_finish (h : Heap τ) (c : Ctl τ) (age : Nat) (seed : Nat) (delta : Nat) (dropped : Nat) (mid : Ctl τ) (retired : Bool) (out : Payload τ .number) :
    Instr τ .finished :=
  .ret ⟨⟨h,c,age,seed,delta,out⟩,dropped,mid,retired⟩

end Engine
end Interval.Live
