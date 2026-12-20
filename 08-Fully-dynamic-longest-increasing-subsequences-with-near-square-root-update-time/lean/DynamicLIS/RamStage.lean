module

public import DynamicLIS.RamCPU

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

inductive Frame (K : Type) where
  | boot (other : Blank K)
  | front (ed : Edit K) (live : Bank K)
  | serve (shadow : Bank K)
  | extend (live : Bank K) (last : Bool)

inductive Stage (K : Type) where
  | choose (n b : Nat) (todo : List K) (P Q : Blank K)
  | load (b : Nat) (todo : List K) (data : Bank K) (Q : Blank K)
  | beginEdit (D : Storage K) (ed : Edit K)
  | run (mode : Frame K) (s : CPU K)
  | transfer (live shadow : Bank K) (last : Bool) (cap : Nat) (src acc : Ref K)
  | done (D : Storage K) (answer : Nat)

def Frame.view : Frame K → Mode K
  | .boot _ => .boot
  | .front ed R => .front ed R.view
  | .serve R => .serve R.view
  | .extend R last => .extend R.view last

def Stage.view : Stage K → Phase K
  | .choose n b xs _ _ => .choose n b xs
  | .load b xs R _ => .load b xs R.view
  | .beginEdit D ed => .beginEdit D.view ed
  | .run mode s => .run mode.view s.view
  | .transfer R S last b r w => .transfer R.view S.view last b r w
  | .done D len => .done D.view len

def start (n cap : Nat) (ws : List K) : Stage K :=
  .choose n 1 ws (.allocate cap) (.allocate cap)

def answer (D : Storage K) := Stage.done D D.report

def switch (R S : Bank K) (last : Bool) : Storage K :=
  if last then ⟨S,R.discard⟩ else ⟨R,S⟩

def Frame.finish (mode : Frame K) (R : Bank K) : Stage K :=
  match mode with
  | .boot Q => answer ⟨R,Q.bank⟩
  | .front ed live => .run (.serve R.snd) (((live.cons R.fst.root).withEdit ed).launch liveCode)
  | .serve shadow =>
    .transfer R.fst shadow R.snd.fst.root.truth R.snd.snd.fst.view.asNat R.snd.snd.snd.root (.num 0)
  | .extend live last => answer (switch live R last)

def tick : Stage K → Stage K
  | .choose n b xs P Q =>
    if n≤b*b then .load b xs P.bank Q else .choose n (b+1) xs P Q
  | .load b (A::xs) R Q => .load b xs (R.cons (.key A)) Q
  | .load b [] R Q => .run (.boot Q) ((R.cons (.num b)).launch bootstrap)
  | .beginEdit D ed => .run (.front ed D.live) ((D.shadow.withEdit ed).launch advanceCopy)
  | .run mode s =>
    if s.view.done then mode.finish s.returned else .run mode s.step
  | .transfer live shadow last b (.ptr i) acc =>
    let cell := live.mem.read i
    .transfer live ⟨shadow.mem.push cell.1 acc,shadow.root⟩ last b cell.2 (.ptr shadow.mem.used)
  | .transfer live shadow last b _ acc =>
    .run (.extend live last) ((shadow.withPacket (.ofBool last) (.num b) acc).launch backupCode)
  | .done D len => .done D len

def after (s : Stage K) : Nat → Stage K
  | 0 => s
  | t+1 => after (tick s) t

end DynamicLIS.Square.RAM
