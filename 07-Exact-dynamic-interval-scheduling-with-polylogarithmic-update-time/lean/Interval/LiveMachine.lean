module

public import Interval.LiveEpoch

@[expose] public section

namespace Interval.Live
open Direct
open OrderedKeys (LegalStream)
variable {τ : Domain}


theorem opening_le (w : Params) (m : Nat) :
    opening (effective w) m ≤ K*(w.w+1)*(m+1) := by
  unfold opening block
  rw [← Nat.mul_assoc,Nat.mul_right_comm 60000]
  exact Nat.mul_le_mul_right (m+1) (Nat.mul_le_mul (show 60000*6400 ≤ K by unfold K; decide) (effective_ok w).2)

theorem edit_le_cubic (w : Params) :
    editTime (effective w) ≤ K*(w.w+1)^3 := by
  have lo : 1 ≤ line (effective w)^2 := Nat.pow_pos (Nat.succ_pos _)
  have b : 3*stageRate (effective w)+15001 ≤ 1000000*line (effective w)^2 := by
    unfold stageRate; omega
  apply Nat.le_trans (Nat.mul_le_mul_left _ b)
  unfold block
  rw [Nat.mul_mul_mul_comm,Nat.mul_comm (line _),← Nat.pow_succ]
  exact Nat.mul_le_mul (by unfold K; decide)
    (Nat.pow_le_pow_left (effective_ok w).2 _)

/-- A constant-field cache read agrees with the optimum even when
the remaining trace is empty. -/
def Cached (w : Params) (xs : Pool τ.T) (r : Result (Store τ)) : List (Edit τ.T) → Prop
  | [] => read r.state = r.answer ∧ MaximumPacking xs (read r.state)
  | e::es => read r.state = r.answer ∧ MaximumPacking xs (read r.state) ∧
    Cached w (applyEdit xs e) ((scheduler τ).step w r.state e) es

theorem ledger_sound (w : Params) (xs : Pool τ.T) (r : Result (Store τ))
    (es : List (Edit τ.T)) (credit budget : Nat)
    (h : Invariant (effective w) r.state xs es credit)
    (readOK : r.answer = read r.state)
    (space : r.peak ≤ K*w.n) (trace : LegalStream w.n xs es)
    (time : r.work+credit+editTime (effective w)*es.length ≤ budget) :
    answerChecks (scheduler τ) w (K*w.n) xs r budget es ∧ Cached w xs r es := by
  induction es generalizing xs r credit budget with
  | nil =>
    have answer := h.answer
    exact ⟨⟨readOK.symm ▸ answer,space,by omega⟩,readOK.symm,answer⟩
  | cons e es ih =>
    obtain ⟨legal,tail⟩ := trace
    obtain ⟨_,rd,peak,next,inv,bill⟩ := advance_ok (effective_ok w).1 h legal
    rw [List.length_cons,Nat.mul_succ] at time
    have ok := ih (applyEdit xs e) _ next (budget-r.work) inv rd peak tail (by omega)
    exact ⟨⟨readOK.symm ▸ h.answer,space,by omega,ok.1⟩,readOK.symm,h.answer,ok.2⟩

theorem trace_ok (w : Params) (xs : Pool τ.T) (es : List (Edit τ.T))
    (valid : Valid w.n xs) (legal : LegalStream w.n xs es) :
    answerChecks (scheduler τ) w (K*w.n) xs ((scheduler τ).init w xs)
      (K*(w.w+1)*(xs.length+1) + K*(w.w+1)^3*es.length) es ∧
    Cached w xs ((scheduler τ).init w xs) es := by
  obtain ⟨_,readOK,space,c,h,pay⟩ := openStore_ok (effective_ok w).1 valid es
  exact ledger_sound w xs _ es c _ h readOK space legal
    (Nat.add_le_add (Nat.le_trans pay (opening_le w _))
      (Nat.mul_le_mul_right _ (edit_le_cubic w)))

theorem scheduler_target (τ : Domain) : Compact.Target4 (scheduler τ) K :=
  fun w xs es valid legal => (trace_ok w xs es valid legal).1

end Interval.Live
