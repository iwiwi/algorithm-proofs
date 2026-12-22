module

public import RangeMode.AgCompose

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe

def running (key val : Nat → Nat) (j : Nat) : Tape := fun k =>
  if j=0 then 0 else
    let a := Directory.champion val j
    if k=0 then key a else val a

theorem running_succ (key val : Nat → Nat) (j k : Nat) :
    let fresh := if k=0 then key j else val j
    let v := running key val j
    running key val (j+1) k =
      if j=0 then fresh else if v 1 < val j then fresh else v k := by
  simp only [running,Nat.succ_ne_zero,↓reduceIte,Directory.champion]
  by_cases hj : j=0
  · subst j; simp [Directory.champion]
  simp only [hj,↓reduceIte]
  split <;> split <;> simp_all

variable {I : Type} {e : Env I} {n : I → Nat} {key val τ : I → Nat → Nat}

/-- The callback is compiled once as a loop body and can be run a constant
number of times per candidate. No earlier candidate is evaluated again. -/
theorem tournament (he : Room e) (hn : Know e n) (hp : ∀ i, 0<n i)
    (item : ∀ {J : Type} {g : Env J} {f : J → I} {x : J → Nat}, Refines e g f →
      Know g x → (∀ i, x i<n (f i)) →
      Eval g (fun j => key (f j) (x j)) (fun j => τ (f j) (x j)) ∧
      Eval g (fun j => val (f j) (x j)) (fun j => τ (f j) (x j))) :
    Eval e (fun i => key i (Directory.champion (val i) (n i)))
      (fun i => n i+total (n i) (τ i)) := by
  let v := fun i => running (key i) (val i)
  let g := e.iter n 2 v
  have start (j : Nat) (_ : j<2) : Know e (fun i => v i 0 j) :=
    Know.zero _
  have step : Tuple g 2 (fun p => v p.i (p.j+1)) (fun p => τ p.i p.j) := by
    have ref := e.iter_refines n 2 v
    have idx := Know.index e n 2 v
    obtain ⟨hk,hw⟩ := item ref idx (fun p => p.lt)
    have prv := Know.acc e n 2 v (by decide : 1<2)
    intro j hj
    have keep := Know.acc e n 2 v hj
    have fresh : Eval g (fun p => if j=0 then key p.i p.j else val p.i p.j)
        (fun p => τ p.i p.j) := by
      by_cases hz : j=0
      · exact hk.congr (fun _ => (ite_eq_left hz).symm)
      exact hw.congr (fun _ => (ite_eq_right hz).symm)
    have inner := (prv.eval _).choose hw fresh (keep.eval _)
    apply ((idx.eval _).choose ((he.pull ref).one.eval _) fresh inner).congr
    intro p
    simp only [show p.j<1 ↔ p.j=0 by omega]
    exact (running_succ ..).symm
  apply (iterate0 (v:=v) (τ:=τ) he hn start step 0 (by decide : 0<2)).congr
  intro i
  exact ite_eq_right (Nat.ne_of_gt (hp i))

theorem contest (he : Room e) (hn : Know e n) (hp : ∀ i, 0<n i)
    (score : Instant e val)
    (item : ∀ {J : Type} {g : Env J} {f : J → I} {x : J → Nat}, Refines e g f →
      Know g x → (∀ i, x i<n (f i)) →
      Eval g (fun j => key (f j) (x j)) (fun j => τ (f j) (x j))) :
    Eval e (fun i => key i (Directory.champion (fun k => val i (key i k)) (n i)))
      (fun i => n i+total (n i) (τ i)) := by
  apply tournament he hn hp
  intro J g f x hf hx hlt
  have hh := item hf hx hlt
  exact ⟨hh,Instant.access (score.pull hf) hh⟩

end RangeMode.AG
