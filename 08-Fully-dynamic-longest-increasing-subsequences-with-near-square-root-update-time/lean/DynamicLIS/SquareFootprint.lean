module

public import DynamicLIS.SquareJourney

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace DynamicLIS.Square.Dual
open Machine

variable {K : Type} {x y z v p q : Value K} {h g : Heap K} {a c : Code}
  {i j k m n W t u b : Nat} {ed : Edit K} {ws xs ys part : List K} {A : K}
  {f d r w : Ref K} {last : Bool}

variable {R S T U : Region K} {D E : Store K}

variable [LT K] [DecidableLT K] {s s' s'' : Phase K} {mode : Mode K}

def Mode.held : Mode K → Nat
  | .boot => 0
  | .front _ R | .serve R | .extend R _ => 2*R.heap.used

/-- In words. The controller and temporaries take a fixed reserve.
Each heap allocation has two fields, a stack frame has at most five.
The unconsumed input is included. Code storage is counted separately. -/
def Phase.space (s : Phase K) : Nat :=
  48 + match s with
  | .choose _ _ xs => xs.length
  | .load _ xs R => xs.length+2*R.heap.used
  | .beginEdit D _ | .done D _ => 2*D.live.heap.used+2*D.shadow.heap.used
  | .run mode st => mode.held+st.space
  | .transfer R S _ _ _ _ => 2*R.heap.used+2*S.heap.used

theorem finish_space (mode : Mode K) (R : Region K) :
    (mode.finish R).space≤48+mode.held+2*R.heap.used+20 := by
  cases mode with
  | boot => simp [Mode.finish,finalize,Phase.space,Mode.held,Region.fresh]
  | front ed S =>
    simp only [Mode.finish,Phase.space,Mode.held,Region.snd,Region.withEdit,
      Region.cons,Region.launch,Heap.push,State.space,List.length_nil]
    omega
  | serve S =>
    simp only [Mode.finish,Phase.space,Mode.held,Region.fst]
    omega
  | extend S last =>
    cases last <;> simp [Mode.finish,finalize,Phase.space,Mode.held,promote,Region.discard,
      Heap.clear] <;> omega

theorem tick_space (s : Phase K) : (tick s).space≤s.space+20 := by
  cases s with
  | choose n b xs =>
    rw [tick]
    split <;> simp [Phase.space,Region.fresh]
  | load b xs R =>
    cases xs <;> simp only [tick,Phase.space,Region.cons,Region.launch,State.space,Heap.push,
      Mode.held,List.length_nil,List.length_cons] <;> omega
  | beginEdit D ed =>
    simp only [tick,Phase.space,Region.withEdit,Region.cons,Region.launch,State.space,
      Heap.push,Mode.held,List.length_nil]
    omega
  | run mode st =>
    rw [tick]
    split
    · have h := finish_space mode (returned st)
      have he : (returned st).heap=st.mem := by unfold returned;split <;> rfl
      rw [he] at h
      change _ ≤ 48+(mode.held+st.space)+20
      rw [State.space];omega
    · have h := (step_bound st).2.2
      simp only [Phase.space]
      omega
  | transfer R S last b src acc =>
    cases src <;> simp only [tick,Phase.space,Region.withPacket,Region.cons,Region.launch,
      State.space,Heap.push,Mode.held,List.length_nil] <;> omega
  | done => rw [tick];omega

theorem iterate_space (s : Phase K) (t : Nat) :
    (iterate s t).space≤s.space+20*t := by
  induction t generalizing s with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    rw [iterate]
    have := ih (tick s)
    have := tick_space s
    omega

end DynamicLIS.Square.Dual
