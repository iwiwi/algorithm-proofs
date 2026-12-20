module

public import Interval.StepFrames

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

/- A fixed first-order dispatcher. There are no functional callbacks
among requests, return frames or result records. -/
inductive Instr (τ : Domain) : Port → Type where
  | ret {a} (v : Payload τ a) : Instr τ a
  | go {a} (q : Req τ a) : Instr τ a
  | push {a b} (q : Req τ a) (k : Frame τ a b) : Instr τ b

structure Code (τ : Domain) where
  dispatch : ∀ {a}, Req τ a → Instr τ a
  resume : ∀ {a b}, Frame τ a b → Payload τ a → Instr τ b

variable {a b c : Port}

/-- The continuation is a linked stack, with the same finite frame
layouts at every depth. -/
inductive Stack (τ : Domain) (r : Port) : Port → Type where
  | empty : Stack τ r r
  | more {i j} (k : Frame τ i j) (s : Stack τ r j) : Stack τ r i

inductive Config (τ : Domain) (r : Port) where
  | live {i} (x : Instr τ i) (s : Stack τ r i)
  | halt (value : Payload τ r)

def delivered (P : Code τ) (v : Payload τ a) : Stack τ b a → Config τ b
  | .empty => .halt v
  | .more k s => .live (P.resume k v) s

def next (P : Code τ) : Config τ b → Config τ b
  | .halt v => .halt v
  | .live (.ret v) s => delivered P v s
  | .live (.go q) s => .live (P.dispatch q) s
  | .live (.push q k) s => .live (.go q) (.more k s)

def Frame.charge (k : Frame τ a b) := 1+k.buffers

def Stack.space : {a : Port} → Stack τ b a → Nat
  | _,.empty => 0
  | _,.more k s => k.charge + s.space

def Instr.space : Instr τ a → Nat
  | .ret v => 1+resultCells a v
  | .go q => 1+q.buffers
  | .push q k => 1+q.buffers+k.charge

def scratch : Config τ a → Nat
  | .live x s => x.space+s.space
  | .halt v => resultCells a v

/-- Resource observations are folded outside the control state. -/
structure Reading (τ : Domain) (r : Port) where
  stop : Config τ r
  steps : Nat
  high : Nat

def drive (P : Code τ) : Nat → Config τ b → Nat → Nat → Reading τ b
  | 0,c,t,h => ⟨c,t,h⟩
  | _+1,.halt v,t,h => ⟨.halt v,t,h⟩
  | n+1,.live x s,t,h =>
    drive P n (next P (.live x s)) (t+1) (max h (scratch (.live x s)))

/-- An actual nonempty execution prefix. Only live states step. -/
inductive Steps (P : Code τ) : Config τ b → Config τ b → Nat → Nat → Prop where
  | one {a} (x : Instr τ a) (s : Stack τ b a) :
      Steps P (.live x s) (next P (.live x s)) 1 (scratch (.live x s))
  | append {x y z n m h g} : Steps P x y n h → Steps P y z m g →
      Steps P x z (n+m) (max h g)

variable {P : Code τ} {x y : Config τ b} {n m g h : Nat}

theorem Steps.drive (s : Steps P x y n h) (extra t p : Nat) :
    Engine.drive P (n+extra) x t p =
    Engine.drive P extra y (t+n) (max p h) := by
  induction s generalizing extra t p with
  | one => rw [Nat.add_comm 1,Engine.drive]
  | append _ _ il ir =>
    rw [Nat.add_assoc,il,ir,Nat.add_assoc,Nat.max_assoc]

theorem drive_halt (P : Code τ) (v : Payload τ b) (extra t p : Nat) :
    drive P extra (.halt v) t p = (⟨.halt v,t,p⟩ : Reading τ b) := by
  cases extra <;> rfl

end Engine
end Interval.Live
