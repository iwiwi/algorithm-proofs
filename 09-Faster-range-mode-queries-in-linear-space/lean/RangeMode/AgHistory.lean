module

public import RangeMode.AgCentered

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe Thin

def past (v : Tape) (j k : Nat) := if k<j then v k else 0

theorem past_put (v : Tape) (j k : Nat) :
    (if k=j then v j else past v j k)=past v (j+1) k := by
  by_cases h : k=j
  · subst k; simp [past]
  rw [ite_eq_right h]; unfold past
  simp only [show k<j+1 ↔ k<j from by omega]

theorem history_rate {n t : Nat} (hn : n≤t) :
    n+(n+total n (fun _ => t+(n+n)))+1≤5*(n*t+1) := by
  rw [total_const,Nat.mul_add,Nat.mul_add]
  have := Nat.mul_le_mul_left n hn
  have hh : n≤n*t := by
    cases t with
    | zero => omega
    | succ t => exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  omega

variable {I : Type} {e : Env I} {n t : I → Nat} {v : I → Tape}

theorem Writes.history (hn : Know e n) (ht : ∀ i, n i≤t i)
    (run : ∀ {J : Type} {g : Env J} {f : J → I} {j : J → Nat},
      Refines e g f → Know g j → (∀ i, j i<n (f i)) →
      Access g j (fun i => v (f i)) (fun _ => 0) →
      Eval g (fun i => v (f i) (j i)) (fun i => t (f i))) :
    Writes e n (fun i k => (v i k : Int)) (fun i => n i*t i) (fun i => 2*n i+1) := by
  have h₀ : Access e n (fun i => past (v i) 0) (fun _ => 0) :=
    ⟨fun _ _ _ => (Know.zero _).congr (fun _ => by simp [past])⟩
  refine Writes.congr (Writes.atTime (Writes.iterate
    (r:=fun i j k => (past (v i) j k : Int)) (τ:=fun i _ => t i)
    hn (Writes.constant hn h₀) (b:=fun _ => 0) (fun _ => Nat.le_refl _) ?_)
    5 (fun i => history_rate (ht i))) ?_
  · intro J g f j hf hj hi hc
    have hp : Access g j (fun i => v (f i)) (fun _ => 0) := by
      constructor
      intro K l u k hu hk hl
      apply ((hc.pull hu).at hk (fun i => Nat.lt_trans (hl i) (hi _))).congr
      intro i; rw [past,ite_eq_left (hl i)]
    apply Writes.pin (run hf hj hi hp)
    intro K l u hu hv
    apply (Writes.constant (r:=fun i => past (v (f (u i))) (j (u i)+1))
      (hn.pull (hf.trans hu)) _).mono (fun _ => ht _)
    constructor
    intro L r w k hw hk hl
    have hx := (hc.pull (hu.trans hw)).at hk hl
    exact (hk.eqIf (hj.pull (hu.trans hw)) (hv.pull hw) hx).congr (fun _ => past_put ..)
  intro i k hk; simp only [past,ite_eq_left hk]

end RangeMode.AG
