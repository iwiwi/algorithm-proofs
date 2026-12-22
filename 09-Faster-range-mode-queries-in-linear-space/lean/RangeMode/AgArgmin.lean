module

public import RangeMode.AgSurvey

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe

def minimumIndex (v : Tape) (n : Nat) :=
  let cap := v (Directory.champion v n)
  Directory.champion (fun j => cap-v j) n

variable {I : Type} {e : Env I} {x n t : I → Nat} {v : I → Tape}
  {b : I → Deep.Mask}

theorem steps_pos {n : Nat} (h : 0<n) (t : Nat) : 0<steps n t :=
  Nat.mul_pos h (Nat.succ_pos _)

theorem time_le_steps {n : Nat} (h : 0<n) (t : Nat) : t≤steps n t :=
  Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ h)

theorem Access.maxValue (p : Access e n v t) (he : Room e) (hn : Know e n) (hp : ∀ i, 0<n i) :
    Eval e (fun i => v i (Directory.champion (v i) (n i))) (fun i => steps (n i) (t i)) :=
  (p.mono (fun i => time_le_steps (hp i) (t i))).index (p.argmax he hn hp)
    (fun i => (Directory.champion_spec (hp i) _).1)

theorem Access.reverse (p : Access e n v t) (hx : Know e x) :
    Access e n (fun i k => x i-v i k) t :=
  ⟨fun hf hk hi => ((hx.pull hf).eval _).sub (p.get hf hk hi)⟩

theorem Access.argmin (p : Access e n v t) (he : Room e) (hn : Know e n) (hp : ∀ i, 0<n i) :
    Eval e (fun i => minimumIndex (v i) (n i)) (fun i => steps (n i) (t i)) := by
  apply (p.maxValue he hn hp).letVal
  intro g hf hc
  exact ((p.pull hf).reverse hc).argmax (he.pull hf) (hn.pull hf) (fun _ => hp _)

theorem countBits (he : Room e) (hn : Know e n) (hw : Word e n)
    (hb : ∀ {J : Type} {g : Env J} {f : J → I} {j : J → Nat},
      Refines e g f → Know g j → (∀ i, j i<n (f i)) →
      Test g (fun i => b (f i) (j i)) (fun i => t (f i))) :
    Eval e (fun i => Deep.weight (n i) (b i)) (fun i => steps (n i) (t i)) :=
  Access.sum (v:=fun i j => bit (b i j)) ⟨fun hf hj hi => (hb hf hj hi).bit⟩ he hn
    (hw.le (fun _ => weight_length _ _))

theorem Bits.weight (p : Bits e n b) (he : Room e) (hn : Know e n) (hw : Word e n) :
    Eval e (fun i => Deep.weight (n i) (b i)) n :=
  (countBits (b:=b) (t:=fun _ => 0) he hn hw (fun hf hj hi =>
    (p.get hf hj hi).atTime _)).mono (fun _ => Nat.le_of_eq (Nat.mul_one _))

theorem step_one (score : Tape) (h : Nat) :
    Run.step score h 1=h+minimumIndex (fun j => score (h+j)) h := by
  simp only [Run.step,Nat.one_mul,minimumIndex]

theorem stepChoice (he : Room e) (hn : Know e n) (hp : ∀ i, 0<n i)
    (hw : Word e (fun i => 2*n i))
    (run : ∀ {J : Type} {g : Env J} {f : J → I} {j : J → Nat},
      Refines e g f → Know g j → (∀ i, j i<2*n (f i)) →
      Eval g (fun i => v (f i) (j i)) (fun i => t (f i))) :
    Eval e (fun i => Run.step (v i) (n i) 1) (fun i => steps (n i) (t i)) := by
  have hv : Access e n (fun i j => v i (n i+j)) t := by
    constructor
    intro J g f j hf hj hi
    have hl i : n (f i)+j i<2*n (f i) := by have := hi i; omega
    exact run hf ((hn.pull hf).add hj ((hw.pull hf).le (fun i => Nat.le_of_lt (hl i)))) hl
  apply ((hn.eval _).add (hv.argmin he hn hp) (hw.le _)).congr
  · intro i; exact (step_one ..).symm
  intro i
  have hh := (Run.step_range (v i) (hp i) 1).2
  rw [step_one] at hh; exact Nat.le_of_lt hh

end RangeMode.AG
