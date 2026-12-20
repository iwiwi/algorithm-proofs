module

public import Interval.LiveImplementation

@[expose] public section

namespace Interval.Live
open Direct
open OrderedKeys (LegalStream)
variable {τ : Domain}

namespace Model
open Eval

theorem allowance_start (w : Params) (m : Nat) :
    22 * Live.opening (effective w) m ≤ K*(w.w+1)*(m+1) := by
  unfold Live.opening block
  rw [← Nat.mul_assoc _ 6400,Nat.mul_right_comm 60000,← Nat.mul_assoc,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by unfold K; decide) (effective_ok w).2)

theorem allowance_step (w : Params) : 22 * editTime (effective w) ≤ K*(w.w+1)^3 := by
  have lo : 1 ≤ line (effective w)^2 := Nat.pow_pos (Nat.succ_pos _)
  have b : 3*stageRate (effective w)+15001 ≤ 1000000*line (effective w)^2 := by
    unfold stageRate; omega
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ b))
  unfold block
  rw [Nat.mul_mul_mul_comm,Nat.mul_comm (line _),← Nat.pow_succ,← Nat.mul_assoc]
  exact Nat.mul_le_mul (by unfold K; decide) (Nat.pow_le_pow_left (effective_ok w).2 _)

structure Current (w : Params) (xs : Pool τ.T) (r : Result (State τ)) (budget : Nat) : Prop where
  exactAnswer : MaximumPacking xs r.answer
  constantRead : Visits (query r.state) r.answer 1
  peak : r.peak ≤ K*w.n
  pay : r.work+outstanding r.state ≤ budget

/-- Stronger than answerChecks. At every prefix the machine could also
pay to dispose of all surviving records. Pointwise agreement includes
the new state and the returned value of the costed evaluator. -/
def Verified (w : Params) (xs : Pool τ.T) (r : Result (State τ)) (budget : Nat) :
    List (Edit τ.T) → Prop
  | [] => Current w xs r budget
  | e::es =>
    let z := edit w r.state e
    Current w xs r budget ∧
    (update w r.state.view e).value = (z.state.view,z.answer) ∧
    Verified w (applyEdit xs e) z (budget-r.work) es

theorem projection (w : Params) (xs : Pool τ.T) (r : Result (State τ))
    (budget : Nat) (es : List (Edit τ.T)) (h : Verified w xs r budget es) :
    answerChecks (machine τ) w (K*w.n) xs r budget es := by
  induction es generalizing xs r budget with
  | nil =>
    obtain ⟨e,_,p,t⟩ := h
    exact ⟨e,p,by omega⟩
  | cons e es ih =>
    obtain ⟨⟨a,_,p,t⟩,_,next⟩ := h
    exact ⟨a,p,by omega,ih _ _ _ next⟩

theorem continue_run (w : Params) (xs : Pool τ.T) (r : Result (State τ)) (es : List (Edit τ.T))
    (a budget : Nat) (i : Invariant (effective w) r.state.view xs es a)
    (shape : Shape (effective w).w r.state.view.core.slots)
    (eq : r.answer = Live.read r.state.view) (space : r.peak ≤ K*w.n)
    (legal : LegalStream w.n xs es)
    (paid : r.work+outstanding r.state + 22*a + K*(w.w+1)^3*es.length ≤ budget) :
    Verified w xs r budget es := by
  induction es generalizing xs r a budget with
  | nil =>
    exact ⟨eq.symm ▸ i.answer,eq.symm ▸ quick_ok _,space,by omega⟩
  | cons e es ih =>
    have here : Current w xs r budget :=
      ⟨eq.symm ▸ i.answer,eq.symm ▸ quick_ok _,space,by omega⟩
    obtain ⟨ok,tail⟩ := legal
    obtain ⟨_,readEq,high,next,inv,bill⟩ := advance_ok (effective_ok w).1 i ok
    obtain ⟨v,out,t,p⟩ := edit_ok i shape ok
    have step := (update_ok i ok).eq
    have rate := allowance_step w
    rw [List.length_cons,Nat.mul_succ] at paid
    refine ⟨here,?_,ih (applyEdit xs e) (edit w r.state e) next (budget-r.work)
      ?_ ?_ ?_ ?_ tail (by omega)⟩
    · rw [v,out]; exact step
    · rw [v]; exact inv
    · rw [v]; exact shape_edit shape e
    · rw [v,out]; exact readEq
    · exact Nat.le_trans p high

theorem measured (w : Params) (xs : Pool τ.T) (es : List (Edit τ.T))
    (valid : Valid w.n xs) (legal : LegalStream w.n xs es) :
    let r := start w xs
    (enter w xs).value = (r.state.view,r.answer) ∧
    Verified w xs r (RAM.budget w xs.length es.length) es := by
  obtain ⟨_,rd,space,c,i,pay⟩ := openStore_ok (effective_ok w).1 valid es
  obtain ⟨v,out,t,p⟩ := start_ok w xs valid
  have limit := allowance_start w xs.length
  refine ⟨?_,continue_run w xs (start w xs) es c _ ?_ ?_ ?_ (Nat.le_trans p space) legal ?_⟩
  · dsimp only; rw [v,out]; exact (enter_ok w xs valid.2.1).eq
  · rw [v]; exact i
  · rw [v]; exact shape_init ..
  · rw [v,out]; exact rd
  · unfold RAM.budget; omega

theorem theorem4 (τ : Domain) : Compact.Target4 (machine τ) K := by
  intro w xs es valid legal
  exact projection w xs _ _ es (measured w xs es valid legal).2

end Model
end Interval.Live
