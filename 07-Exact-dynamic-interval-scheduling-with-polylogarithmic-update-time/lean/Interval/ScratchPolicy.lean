module

public import Interval.HostCapacity

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Scratch

/- An immutable input has one additional lease over setup, and a
second over sorting. The observer even allows a full copy in both
places. Discharge these leases by the tabulation walk. The program
itself just transfers a reference. -/
def extra : {a : Port} → Req τ a → Nat
  | _,.setup _ xs => xs.length
  | _,.build _ xs => xs.length
  | _,_ => 0

def due : {a : Port} → Req τ a → Nat
  | _,.tabulate _ xs => 3*xs.length
  | _,.setup _ xs => 2*xs.length
  | _,.build _ xs => xs.length
  | _,.init _ xs => xs.length
  | _,_ => 0

def later : {a d : Port} → Frame τ a d → Nat
  | _,_,.sorted _ xs => 3*xs.length
  | _,_,.keys _ xs => 3*xs.length
  | _,_,.spatial _ xs => 3*xs.length
  | _,_,.started _ xs => xs.length
  | _,_,_ => 0

variable {a d : Port}

def owed : Instr τ a → Nat
  | .go q => due q
  | .push q k => due q + later k
  | .ret _ => 0

def stackDue : {a : Port} → Stack τ .finished a → Nat
  | _,.empty => 0
  | _,.more k s => later k + stackDue s

def debt : Config τ .finished → Nat
  | .live i s => owed i + stackDue s
  | .halt _ => 0

def leases : Config τ .finished → Nat
  | .live (.go q) _ => extra q
  | _ => 0

/-- Explicit pool rule. Reserve four fresh scratch records at entry
to a transition, for the new head, a possible continuation and up
to two new list or plan nodes. Even aliases can receive a separate
buffer. Transfer the surviving records and release all others,
including unused reserves. -/
def reserve (x : Config τ .finished) := 4+leases x

def free (x : Config τ .finished) :=
  scratch x + reserve x - scratch (next (program τ) x)

/-- Local checks include the instant before any surplus is released. -/
structure Change (input held copied output pending : Nat) : Prop where
  fits : output ≤ input + (4+copied)
  beforeFree : input + (4+copied) ≤ max input output + 4
  future : copied + held ≤ 3 + pending

def Start (q : Req τ a) :=
  Change (1+q.buffers) (due q) (extra q)
    (dispatch q).space (owed (dispatch q))

def Finish (k : Frame τ a d) (v : Payload τ a) :=
  Change (1+resultCells a v+k.charge) (later k) 0
    (resume k v).space (owed (resume k v))

theorem entry0 {u : Nat} (p : u ≤ 5) : Change 1 0 0 u 0 :=
  ⟨p,by omega,by omega⟩

theorem entry1 : Change 1 0 0 1 0 := entry0 (by decide)
theorem entry2 : Change 1 0 0 2 0 := entry0 (by decide)
theorem ret1 : Change 2 0 0 1 0 := ⟨by decide,by decide,by decide⟩
theorem ret2 : Change 2 0 0 2 0 := ⟨by decide,by decide,by decide⟩

end Scratch
end Engine
end Interval.Live
