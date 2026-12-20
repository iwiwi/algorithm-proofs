module

public import DynamicLIS.SquareController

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

def program :=
  Code.zero.image ++ bootstrap.image ++ advanceCopy.image ++ liveCode.image ++ backupCode.image

theorem program_ok : Known program .zero ∧ Known program bootstrap ∧
    Known program advanceCopy ∧ Known program liveCode ∧ Known program backupCode := by
  suffices ∀ a b c d e : Code, let rom := a.image++b.image++c.image++d.image++e.image
    Known rom a ∧ Known rom b ∧ Known rom c ∧ Known rom d ∧ Known rom e from this _ _ _ _ _
  intro a b c d e
  dsimp only [Known]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> intro x hx <;> simp only [List.mem_append] <;> grind

def Mode.safe (W : Nat) : Mode K → Prop
  | .boot => True
  | .front ed R => rankOf ed≤W ∧ R.safe W
  | .serve R | .extend R _ => R.safe W

def Phase.safe (W : Nat) : Phase K → Prop
  | .choose n b xs => n≤W ∧ b≤W ∧ b*b≤W ∧ xs.length≤W
  | .load b xs R => b≤W ∧ xs.length≤W ∧ R.safe W
  | .beginEdit D ed => D.live.safe W ∧ D.shadow.safe W ∧ rankOf ed≤W
  | .run mode s => mode.safe W ∧ Machine.Valid W program s
  | .transfer R S _ b src acc => R.safe W ∧ S.safe W ∧ b≤W ∧
    Sized W R.heap.used src ∧ Sized W S.heap.used acc
  | .done D len => D.live.safe W ∧ D.shadow.safe W ∧ len≤W

/-- The end point is allowed to be the next round's start.
Each prefix strictly before that point is active and valid. -/
structure Journey (W : Nat) (s : Phase K) (t : Nat) (s' : Phase K) : Prop where
  finish : iterate s t=s'
  before : ∀ j,j<t → (iterate s j).complete=false ∧ (iterate s j).safe W

theorem Journey.zero (s : Phase K) : Journey W s 0 s :=
  ⟨rfl,fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩

theorem Journey.enter (ha : s.complete=false) (hs : s.safe W)
    (ht : Journey W (tick s) t s') : Journey W s (t+1) s' := by
  refine ⟨ht.finish,?_⟩
  intro j hj
  cases j with
  | zero => exact ⟨ha,hs⟩
  | succ _ => exact ht.before _ (by omega)

theorem Journey.one (ha : s.complete=false) (hs : s.safe W) : Journey W s 1 (tick s) :=
  enter ha hs (zero _)

theorem Journey.comp (ha : Journey W s t s') (hb : Journey W s' u s'') :
    Journey W s (t+u) s'' := by
  refine ⟨by rw [iterate_add,ha.finish,hb.finish],?_⟩
  intro j hj
  by_cases hl : j<t
  · exact ha.before j hl
  rw [show j=t+(j-t) by omega,iterate_add,ha.finish]
  exact hb.before _ (by omega)

variable {run : Machine.State K}

theorem lift_steps (hf : Flight W program run t h r) (hi : i≤t) (mode : Mode K) :
    iterate (.run mode run) i=.run mode (Machine.advance run i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iterate_add,ih (by omega),Machine.advance_add,iterate,
      tick,hf.active i hi,ite_eq_right Bool.false_ne_true]
    rfl

theorem flight_ok (hf : Flight W program run t h r) (hm : mode.safe W) :
    Journey W (.run mode run) (t+1) (mode.finish ⟨h,r⟩) := by
  constructor
  · rw [iterate_add,lift_steps hf (Nat.le_refl t),hf.finish]
    rfl
  intro j hj
  rw [lift_steps hf (show j≤t by omega)]
  exact ⟨rfl,hm,hf.valid j (by omega)⟩

theorem Rep.execute (hr : Rep W R x) (hm : mode.safe W) (ha : Known program a)
    (he : Runs W .zero a x y t) :
    ∃ S u,u≤t ∧ Journey W (.run mode (R.launch a)) (u+1) (mode.finish S) ∧
      Rep W S y ∧ S.heap.used≤R.heap.used+u := by
  obtain ⟨u,h,p,hu,hf,hp,hc,hs⟩ :=
    he.flight hr.data hr.safe.1 hr.safe.2 program_ok.1 ha
  exact ⟨⟨h,p⟩,u,hu,flight_ok hf hm,⟨⟨hc,hs⟩,hp⟩,hf.used⟩

end DynamicLIS.Square.Dual
