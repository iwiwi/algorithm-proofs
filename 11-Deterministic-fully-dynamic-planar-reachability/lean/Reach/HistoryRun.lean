module
public import Reach.PhaseHistory

@[expose] public section

/-! Connection of the representation to the exact phase machine, including the computed reset branch. -/
namespace Reach.Process
open Word Alg Model Routine
variable {I J X Y : Type} {Γ : Env I} {n k i j a b : Nat} {A U : Arcs} {L R : List Cmd}
variable {P R : Nat → Nat} [Store X] {V : Picture X}

variable {d h : Term} {c : Nat}

def Boots (P R : Nat → Nat) (V : Picture X) (d : Term) (c : Nat) :=
  ∀ f : Source, ∃ t, Eval (words f.n c) d (source f) t (encoded P V f []) ∧
    t ≤ epoch f.n c (P f.n) (R f.n)

def Runs (P R : Nat → Nat) (V : Picture X) (h : Term) (c : Nat) :=
  ∀ j : Call P, ∃ t, Eval (words j.size c) h (args V j) t (reply V j) ∧
    t ≤ Alg.factor j.size c * effort R j

theorem Runs.respond (u : Runs P R V h c) (j : Call P) :
    Response h j.size c (P j.size) (R j.size) (tracks P V j.size)
      (applied j.start.list j.log) j.log.length (encoded P V j.start j.log) j.op := by
  obtain ⟨t,e,q⟩ := u j
  unfold reply at e
  unfold effort at q
  by_cases k : j.op.kind = .ask
  · rw [ite_eq_left k] at q e
    exact .ask _ _ _ _ k e q j.correct
  rw [ite_eq_right k] at q e
  by_cases endPhase : j.log.length+1 = P j.size
  · rw [ite_eq_left endPhase] at q e
    obtain ⟨L,r,d,a⟩ := j.rebuild
    rw [r] at e
    exact .reset _ L _ k endPhase e (by rw [epoch_eq]; exact q) d a
  rw [ite_eq_right endPhase] at q e
  have z : j.log.length < P j.size := j.age
  exact .edit _ _ _ k (by omega) e q
    ⟨j.start.list,j.start.distinct,j.start.legal,j.op::j.log,rfl,rfl,rfl⟩

theorem rules (l : Boots P R V d c) (u : Runs P R V h c) (n : Nat) :
    Rules d h n c (P n) (R n) (tracks P V n) := by
  constructor
  · intro A t g
    let f : Source := ⟨n,A,t,g⟩
    obtain ⟨k,e,a⟩ := l f
    exact ⟨_,_,e,a,A,t,g,[],rfl,rfl,rfl⟩
  rintro G i x o b h ⟨B,t,g,H,rfl,rfl,rfl⟩ a
  exact u.respond ⟨⟨n,B,t,g⟩,H,o,h,b,a⟩

theorem runs_periodic (sc : Scale a b P R k) (l : Boots P R V d c) (u : Runs P R V h c) :
    Periodic a b :=
  ⟨P,R,k,c,d,h,sc,fun n => ⟨tracks P V n,rules l u n⟩⟩

end Reach.Process
