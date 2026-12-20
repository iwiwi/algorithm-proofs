module

public import DynamicLIS.SquareArgs

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace DynamicLIS.Square.Dual
open Machine

variable {K : Type} {x y z v p q : Value K} {h g : Heap K} {a c : Code}
  {i j k m n W t u b : Nat} {ed : Edit K} {ws xs ys part : List K} {A : K}
  {f d r w : Ref K} {last : Bool}

variable {R S T U : Region K} {D E : Store K}

/-- Closing a controller tick also returns the newly cached answer. -/
inductive Mode (K : Type) where
  | boot
  | front (ed : Edit K) (live : Region K)
  | serve (shadow : Region K)
  | extend (live : Region K) (last : Bool)

inductive Phase (K : Type) where
  | choose (n b : Nat) (todo : List K)
  | load (b : Nat) (todo : List K) (data : Region K)
  | beginEdit (D : Store K) (ed : Edit K)
  | run (mode : Mode K) (s : Machine.State K)
  | transfer (live shadow : Region K) (last : Bool) (cap : Nat) (src acc : Ref K)
  | done (D : Store K) (answer : Nat)

def Region.launch (R : Region K) (a : Code) : Machine.State K :=
  ⟨R.heap,[],.run .zero a R.root⟩

def returned (s : Machine.State K) : Region K :=
  match s.ctrl with
  | .ret p => ⟨s.mem,p⟩
  | _ => ⟨s.mem,.num 0⟩

def Region.asNat (R : Region K) : Nat :=
  match R.root with
  | .num k => k.toNat
  | _ => 0

def finalize (D : Store K) := Phase.done D D.report

def promote (R S : Region K) (last : Bool) : Store K :=
  if last then ⟨S,R.discard⟩ else ⟨R,S⟩

def Mode.finish (mode : Mode K) (R : Region K) : Phase K :=
  match mode with
  | .boot => finalize ⟨R,.fresh⟩
  | .front ed live => .run (.serve R.snd) (((live.cons R.fst.root).withEdit ed).launch liveCode)
  | .serve shadow =>
    .transfer R.fst shadow R.snd.fst.root.truth R.snd.snd.fst.asNat R.snd.snd.snd.root (.num 0)
  | .extend live last => finalize (promote live R last)

def Phase.complete : Phase K → Bool
  | .done .. => true
  | _ => false

variable [LT K] [DecidableLT K]

/-- One transition has bounded fan-in, word operations, comparisons
and random accesses. The only unbounded loop is iteration of tick. -/
def tick : Phase K → Phase K
  | .choose n b xs =>
    if n≤b*b then .load b xs .fresh else .choose n (b+1) xs
  | .load b (A::xs) R => .load b xs (R.cons (.key A))
  | .load b [] R => .run .boot ((R.cons (.num b)).launch bootstrap)
  | .beginEdit D ed => .run (.front ed D.live) ((D.shadow.withEdit ed).launch advanceCopy)
  | .run mode s =>
    if s.done then mode.finish (returned s) else .run mode (Machine.step s)
  | .transfer live shadow last b (.ptr i) acc =>
    let cell := live.heap.read i
    .transfer live ⟨shadow.heap.push cell.1 acc,shadow.root⟩ last b cell.2 (.ptr shadow.heap.used)
  | .transfer live shadow last b _ acc =>
    .run (.extend live last) ((shadow.withPacket (.ofBool last) (.num b) acc).launch backupCode)
  | .done D len => .done D len

def iterate (s : Phase K) : Nat → Phase K
  | 0 => s
  | t+1 => iterate (tick s) t

theorem iterate_add (s : Phase K) (t u : Nat) :
    iterate s (t+u)=iterate (iterate s t) u := by
  induction t generalizing s with
  | zero => rw [Nat.zero_add];rfl
  | succ t ih => simp only [Nat.succ_add,iterate,ih]

end DynamicLIS.Square.Dual
