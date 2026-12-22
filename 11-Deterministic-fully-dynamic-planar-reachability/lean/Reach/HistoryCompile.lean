module
public import Reach.HistoryEnv

@[expose] public section

/-! Uniform history implementations imply the periodic word bound with one shared polynomial word exponent. -/
namespace Reach.Process
open Word Alg Model Routine
variable {I J X Y : Type} {Γ : Env I} {n k i j a b : Nat} {A U : Arcs} {L R : List Cmd}
variable {P R : Nat → Nat} [Store X] {V : Picture X}

theorem scale_positive (s : Scale a b P R k) (n : Nat) : 0 < P n ∧ 0 < R n := by
  have h := s.enough n
  exact ⟨Nat.pos_of_ne_zero (fun e => by simp [e] at h),Nat.pos_of_ne_zero
    (fun e => by simp [e] at h)⟩

theorem Call.price (sc : Scale a b P R k) (j : Call P) :
    0 < R j.size ∧ R j.size ≤ effort R j := by
  have pos := scale_positive sc j.size
  refine ⟨pos.2,?_⟩
  unfold effort
  split
  · exact Nat.le_refl _
  split
  · exact Nat.le_mul_of_pos_left _ pos.1
  exact Nat.le_refl _

theorem bill_le {c e t : Nat} (h : 0 < t) (u : c+1 ≤ e) :
    bill n c t ≤ Alg.factor n e * t := by
  have a : t+1 ≤ 2*t := by omega
  have v := Alg.factor_mono n u
  unfold bill
  apply Nat.le_trans (Nat.mul_le_mul_left _ a)
  rw [←Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  have l : 2 * Alg.factor n c ≤ Alg.factor n (c+1) := by
    rw [Alg.factor,Nat.mul_comm 2,Alg.factor,Nat.pow_succ]
    exact Nat.mul_le_mul_left _ (large_log n)
  rw [Nat.mul_comm]; exact Nat.le_trans l v

def coldCost (f : Source) := f.n

theorem compiled (sc : Scale a b P R k) (v : Fits P V)
    (s : Makes cold (fun f => encoded P V f []) coldCost)
    (t : Makes (warm v (ScalePeriod sc)) (reply V) (effort R)) :
    Periodic a b := by
  obtain ⟨d,c,l⟩ := s
  obtain ⟨h,e,q⟩ := t
  apply runs_periodic (d:=d) (h:=h) (c:=max c e+1) (V:=V) sc
  · intro f
    obtain ⟨u,m,y⟩ := l f
    rw [epoch_eq]
    have a := sc.enough f.n
    refine ⟨u,m.widen (words_mono _ (by omega)),?_⟩
    exact Nat.le_trans y (Nat.le_trans (bill_mono f.n (show coldCost f ≤ P f.n * R f.n
      by unfold coldCost; omega) (Nat.le_refl _)) (bill_le (by omega) (by omega)))
  intro j
  obtain ⟨u,m,y⟩ := q j
  have z := j.price sc
  exact ⟨u,m.widen (words_mono _ (by omega)),Nat.le_trans y (bill_le (by omega) (by omega))⟩

theorem cold_n : Quick cold Source.n :=
  (show Quick cold (fun f => (f.n,f.raw)) from (identity _).eq (fun _ => rfl)).first

theorem cold_raw : Quick cold Source.raw :=
  (show Quick cold (fun f => (f.n,f.raw)) from (identity _).eq (fun _ => rfl)).second

theorem warm_read (v : Fits P V) (s : bounded id P) :
    Quick (warm v s) (fun j => (header P V j.start j.log,j.cmd)) :=
  (identity _).eq (fun _ => rfl)

end Reach.Process
