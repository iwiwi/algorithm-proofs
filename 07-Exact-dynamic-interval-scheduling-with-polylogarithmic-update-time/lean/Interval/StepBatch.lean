module

public import Interval.StepSearch

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

def choose (h : Heap τ) (test : Test τ) (x y : Point τ) : Req τ .choice :=
  match test.prior with
  | none => .joinTest h test.u test.v x y
  | some (p,z) => .changeTest h test.u test.v p z x y

def op_emit (h : Heap τ) (test : Test τ) (n : Nat) (a : Point τ) (b : Point τ) (rest : Commands τ) :
    Instr τ .batch :=
  match n with
  | 0 => .ret ⟨rest,0,0⟩
  | n+1 => .push (choose h test a b) (.choice h test n a b rest)

def op_send (h : Heap τ) (a : Point τ) (n : Nat) (p : Ptr τ) (rest : Commands τ) :
    Instr τ .batch :=
  match n with
  | 0 => .ret ⟨rest,0,1⟩
  | n+1 =>
    match Phys.peek h p with
    | .run v => .ret ⟨(a,say v)::rest,1,1⟩
    | .node _ _ _ k l r => .push (.send h k n r rest) (.sendR h a n l)

def op_plan (d : Nat) (n : Nat) (xs : Commands τ) :
    Instr τ .median :=
  match d with
  | 0 => .ret ⟨.page .clear,xs,1⟩
  | d+1 =>
    if n ≤ 1 then .ret ⟨.page ((xs.head?.map Prod.snd).getD .clear),xs.tail,1⟩
    else .push (.plan d (n/2) xs) (.planL d (n-n/2))

def op_compile (h : Heap τ) (s : Sources τ) (copy : Bool) (xs : Batch τ) :
    Instr τ .table :=
  .push (.plan xs.leaves xs.leaves xs.actions) (.planned h s copy xs.time)

def op_repair (h : Heap τ) (w : Params) (x : Point τ) (s : Sources τ) (test : Test τ) (yes : Bool) :
    Instr τ .table :=
  if yes then .push (.emit h test (fuel w) .bot x []) (.compile h s false)
  else .ret ⟨h,⟨blankPair τ,0⟩⟩

def op_copy (g : Heap τ) (h : Heap τ) (m : Two τ) (base : Ptr τ) :
    Instr τ .table :=
  if (Phys.sample g m.full).isSome then
    .push (.send g .bot (g.length+1) m.mask []) (.compile h (Phys.initial base) true)
  else .ret ⟨h,⟨blankPair τ,0⟩⟩

def k_choice (h : Heap τ) (test : Test τ) (n : Nat) (a : Point τ) (b : Point τ) (rest : Commands τ) (out : Payload τ .choice) :
    Instr τ .batch :=
  match out with
  | .use c => .ret ⟨(a,c)::rest,1,0⟩
  | .cut k => .push (.emit h test n k b rest) (.emitR h test n a k)

def k_emitR (h : Heap τ) (test : Test τ) (n : Nat) (a : Point τ) (k : Point τ) (out : Payload τ .batch) :
    Instr τ .batch :=
  .push (.emit h test n a k.prev out.actions) (.emitL out.leaves)

def k_emitL (r : Nat) (out : Payload τ .batch) :
    Instr τ .batch :=
  .ret ⟨out.actions,out.leaves+r,0⟩

def k_sendR (h : Heap τ) (a : Point τ) (n : Nat) (p : Ptr τ) (out : Payload τ .batch) :
    Instr τ .batch :=
  .push (.send h a n p out.actions) (.sendL out.leaves out.time)

def k_sendL (r : Nat) (d : Nat) (out : Payload τ .batch) :
    Instr τ .batch :=
  .ret ⟨out.actions,out.leaves+r,1+out.time+d⟩

def k_planL (d : Nat) (n : Nat) (out : Payload τ .median) :
    Instr τ .median :=
  .push (.plan d n out.rest) (.planR (firstKey out.rest) out.plan out.ticks)

def k_planR (k : Point τ) (l : Plan τ) (d : Nat) (out : Payload τ .median) :
    Instr τ .median :=
  .ret ⟨.node k l out.plan,out.rest,d+out.ticks+1⟩

def k_planned (h : Heap τ) (s : Sources τ) (copy : Bool) (time : Nat) (out : Payload τ .median) :
    Instr τ .table :=
  .push (.assemble h out.plan s) (.compiled copy time out.ticks)

def k_compiled (copy : Bool) (time : Nat) (ticks : Nat) (out : Payload τ .panel) :
    Instr τ .table :=
  let size := if copy then 1+time+ticks+out.bill else 1+2*ticks+out.bill
  .ret ⟨out.mem,⟨out.value,size⟩⟩

def k_compile (h : Heap τ) (s : Sources τ) (copy : Bool) (out : Payload τ .batch) :
    Instr τ .table :=
  .go (.compile h s copy out)

end Engine
end Interval.Live
