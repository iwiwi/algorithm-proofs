module

public import RangeMode.AgItemHash

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe

def ModVal {I : Type} (e : Env I) (x t : I → Nat) := RingEval e (fun i => (x i : Int)) t

theorem total_cast (n : Nat) (v : Tape) :
    sumI n (fun j => (v j : Int))=(total n v : Int) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumI,total,ih,Int.natCast_add]

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {x y n t u : I → Nat} {v : I → Tape}

theorem Eval.modVal (h : Eval e x t) : ModVal e x t := h.residueNat

theorem Know.modVal (h : Know e x) (t : I → Nat) : ModVal e x t := (h.eval t).modVal

theorem ModVal.ring (h : ModVal e x t) : RingEval e (fun i => (x i : Int)) t := h

theorem ModVal.lit (e : Env I) (k : Nat) (t : I → Nat) : ModVal e (fun _ => k) t :=
  (RingKnow.litNat e k).eval t

theorem ModVal.add (h : ModVal e x t) (k : ModVal e y t) : ModVal e (fun i => x i+y i) t :=
  (h.ring.add k.ring).congr (fun _ => Int.natCast_add .. |>.symm)

theorem ModVal.mul (h : ModVal e x t) (k : ModVal e y t) : ModVal e (fun i => x i*y i) t :=
  (h.ring.mul k.ring).congr (fun _ => Int.natCast_mul .. |>.symm)

theorem ModVal.pull (h : ModVal e x t) (hf : Refines e g f) :
    ModVal g (fun i => x (f i)) (fun i => t (f i)) := h.ring.pull hf

theorem ModVal.mono (h : ModVal e x t) (ht : ∀ i, t i≤u i) : ModVal e x u :=
  h.ring.mono ht

theorem ModVal.recover (h : ModVal e x t) (hw : Word e x) : Eval e x t :=
  Eval.congr h.ring (fun i => by rw [residue_nat,Nat.mod_eq_of_lt (hw i)])

theorem ModVal.sum (he : Room e) (hn : Know e n)
    (run : ∀ {J : Type} {g : Env J} {f : J → I} {j : J → Nat}, Refines e g f →
      Know g j → (∀ i, j i<n (f i)) →
      ModVal g (fun i => v (f i) (j i)) (fun i => t (f i))) :
    ModVal e (fun i => total (n i) (v i)) (fun i => steps (n i) (t i)) := by
  have hp : Terms e n (fun i j => (v i j : Int)) (fun i _ => t i) :=
    ⟨fun hf hj hi => run hf hj hi⟩
  exact ((hp.sum he hn).congr (fun _ => total_cast ..)).mono
    (fun i => by rw [steps,total_const,Nat.mul_add,Nat.mul_one,Nat.add_comm]; exact Nat.le_refl _)

end RangeMode.AG
