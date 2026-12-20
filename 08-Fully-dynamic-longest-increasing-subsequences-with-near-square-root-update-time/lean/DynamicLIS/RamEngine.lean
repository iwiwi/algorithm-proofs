module

public import DynamicLIS.RamLayout

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace DynamicLIS.Square.RAM
open Machine Dual

variable {K : Type} {x y z : Value K} {a c : Code}
  {i j k m n W t u b lo hi : Nat} {ed : Edit K} {ws xs ys : List K} {A : K}
  {f d r w : Ref K} {last : Bool}

variable {B B' : Buffer K}

variable {R S T : Bank K} {D E : Storage K}

variable [LT K] [DecidableLT K] {cpu : CPU K}

variable {s s' : Stage K} {mode : Frame K}

variable {v v' v'' : Device K}

variable {code : Layout} {unit : Processor K} {P : List Code} {C : Nat}

/-- Physical states. Each instruction reference is just a number.
Input uses a forward stream, and continuations use a stack. -/
inductive Engine (K : Type) where
  | plan (n : Nat) (input : List K) (power bits : Nat)
  | fill (n : Nat) (input : List K) (todo : Nat) (P Q : Blank K)
  | choose (n b : Nat) (todo : List K) (P Q : Blank K)
  | load (b : Nat) (todo : List K) (data : Bank K) (Q : Blank K)
  | beginEdit (D : Storage K) (ed : Edit K)
  | run (mode : Frame K) (s : Processor K)
  | transfer (live shadow : Bank K) (last : Bool) (cap : Nat) (src acc : Ref K)
  | done (D : Storage K) (answer : Nat)

def Engine.init (n : Nat) (xs : List K) := Engine.plan n xs 1 0
def Engine.returned (D : Storage K) := Engine.done D D.report

def Engine.complete : Engine K → Bool
  | .done .. => true
  | _ => false

def Engine.dispatch (k : Layout) (mode : Frame K) (R : Bank K) : Engine K :=
  match mode with
  | .boot Q => returned ⟨R,Q.bank⟩
  | .front ed live => .run (.serve R.snd) (k.enter k.serve ((live.cons R.fst.root).withEdit ed))
  | .serve shadow =>
    .transfer R.fst shadow R.snd.fst.root.truth R.snd.snd.fst.view.asNat R.snd.snd.snd.root (.num 0)
  | .extend live last => returned (switch live R last)

def Engine.step (k : Layout) : Engine K → Engine K
  | .plan n xs p j =>
    if p≤n+1 then .plan n xs (p+p) (j+1)
    else .fill n xs (80000000000*(j*j)*(n+1)) (.allocate 0) (.allocate 0)
  | .fill n xs 0 P Q => .choose n 1 xs P Q
  | .fill n xs (t+1) P Q => .fill n xs t P.grow Q.grow
  | .choose n b xs P Q =>
    if n≤b*b then .load b xs P.bank Q else .choose n (b+1) xs P Q
  | .load b (A::xs) R Q => .load b xs (R.cons (.key A)) Q
  | .load b [] R Q => .run (.boot Q) (k.enter k.boot (R.cons (.num b)))
  | .beginEdit D ed => .run (.front ed D.live) (k.enter k.front (D.shadow.withEdit ed))
  | .run mode s =>
    if s.halted then dispatch k mode s.returned else .run mode (s.step k.rom)
  | .transfer live shadow last b (.ptr i) acc =>
    let cell := live.mem.read i
    .transfer live ⟨shadow.mem.push cell.1 acc,shadow.root⟩ last b cell.2 (.ptr shadow.mem.used)
  | .transfer live shadow last b _ acc =>
    .run (.extend live last) (k.enter k.extend (shadow.withPacket (.ofBool last) (.num b) acc))
  | .done D len => .done D len

def Engine.runFor (k : Layout) (s : Engine K) : Nat → Engine K
  | 0 => s
  | t+1 => (s.step k).runFor k t

theorem Engine.runFor_add (k : Layout) (s : Engine K) (t u : Nat) :
    s.runFor k (t+u)=(s.runFor k t).runFor k u := by
  induction t generalizing s with
  | zero => rw [Nat.zero_add];rfl
  | succ t ih => simp only [Nat.succ_add,runFor,ih]

end DynamicLIS.Square.RAM
