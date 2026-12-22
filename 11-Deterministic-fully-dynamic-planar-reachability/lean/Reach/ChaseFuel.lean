module
public import Reach.ChaseBound

@[expose] public section

/-! A total evaluator of the first stopping point on a finite table. The RAM realization retains its sharper output-sensitive loop bound. -/
namespace Reach.Chase
open Tape Alg Word
variable {X : Type} {f : Nat → Nat} {x y z k : Nat} {L R : List Nat}

def trial (f : Nat → Nat) (y : Nat) : Nat → Nat → Option (List Nat)
  | 0,x => if x = y then some [] else none
  | k+1,x => if x = y then some [] else (trial f y k (f x)).map (x::·)

theorem trial_sound (m : trial f y k x = some L) : Until f x y L := by
  induction k generalizing x L with
  | zero =>
    rw [trial] at m
    split at m
    · cases m; subst x; exact ⟨.stop _,rfl,by simp⟩
    contradiction
  | succ k ih =>
    rw [trial] at m
    split at m
    · cases m; subst x; exact ⟨.stop _,rfl,by simp⟩
    rename_i z
    obtain ⟨u,h,rfl⟩ := Option.map_eq_some_iff.mp m
    have t := ih h
    exact ⟨.go t.walk,rfl,List.forall_mem_cons.mpr ⟨z,t.openRun⟩⟩

theorem trial_complete (h : Until f x y L) (t : L.length ≤ k) : trial f y k x = some L := by
  induction L generalizing x k with
  | nil =>
    obtain rfl := nil_line h.walk
    cases k <;> simp [trial]
  | cons w l ih =>
    obtain ⟨rfl,u⟩ := step_line h.walk
    cases k with
    | zero => simp at t
    | succ k =>
      have d := ih ⟨u,rfl,fun _ q => h.openRun _ (.tail _ q)⟩ (Nat.le_of_succ_le_succ t)
      rw [trial,ite_eq_right (h.openRun _ (.head _)),d]; rfl

theorem trial_eq (g : ∀ i, f i ∈ R) (x y : Nat) :
    (trial f y (R.length+1) x).getD [] = follow f x y := by
  cases m : trial f y (R.length+1) x with
  | some L => exact (follows (trial_sound m)).symm
  | none =>
    have v : ¬ ∃ L, Until f x y L := by
      rintro ⟨L,h⟩
      have e := trial_complete h (range_length h g)
      rw [m] at e
      contradiction
    rw [follow,dite_eq_right v]; rfl

end Reach.Chase
