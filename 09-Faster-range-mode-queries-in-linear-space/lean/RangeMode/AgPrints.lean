module

public import RangeMode.AgCodecElement

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Probe

abbrev Prints {I : Type} (e : Env I) (n : I → Nat) (v : I → Mem) (t s : I → Nat) :=
  Writes e n v (fun i => n i*t i) s

variable {I : Type} {e : Env I} {n m t s z : I → Nat} {v u : I → Mem} {r : I → Tape}

theorem steps_const {n t : Nat} (h : 0<t) : steps n t+1≤2*(n*t+1) := by
  rw [steps,Nat.mul_succ]; have := Nat.le_mul_of_pos_right n h; omega

theorem Writes.times {w : I → Nat → Mem} (hn : Know e n) (hp : ∀ i, 0<t i)
    (row : ∀ {J : Type} {g : Env J} {f : J → I} {j : J → Nat},
      Refines e g f → Know g j → (∀ i, j i<n (f i)) →
      Writes g (fun i => m (f i)) (fun i => w (f i) (j i)) (fun i => t (f i))
        (fun i => s (f i))) :
    Writes e (fun i => n i*m i) (fun i => Thin.pack (m i) (w i))
      (fun i => n i*t i) s :=
  (Writes.grid hn row).atTime 2 (fun i => steps_const (hp i))

theorem Prints.grid {w : I → Nat → Mem} (hn : Know e n)
    (hm : ∀ i, 0<m i) (ht : ∀ i, 0<t i)
    (row : ∀ {J : Type} {g : Env J} {f : J → I} {j : J → Nat},
      Refines e g f → Know g j → (∀ i, j i<n (f i)) →
      Prints g (fun i => m (f i)) (fun i => w (f i) (j i)) (fun i => t (f i))
        (fun i => s (f i))) :
    Prints e (fun i => n i*m i) (fun i => Thin.pack (m i) (w i)) t s :=
  (Writes.times hn (fun i => Nat.mul_pos (hm i) (ht i)) row).mono
    (fun _ => Nat.le_of_eq (Nat.mul_assoc ..).symm)

theorem Prints.nat (hn : Know e n) (ht : ∀ i, 0<t i) (hr : Access e n r t) :
    Prints e n (fun i j => (r i j : Int)) t s :=
  (Writes.nat hn hr).atTime 2 (fun i => steps_const (ht i))

theorem Prints.append (hv : Prints e n v t s) (hu : Prints e m u t s) :
    Prints e (fun i => n i+m i) (fun i => Thin.append (n i) (v i) (u i)) t s :=
  (Writes.append hv hu).mono (fun _ => Nat.le_of_eq (Nat.add_mul ..).symm)

theorem Prints.make (hv : Writes e n v t s) (hp : ∀ i, 0<n i) :
    Prints e n v t s := hv.mono (fun i => Nat.le_mul_of_pos_left _ (hp i))

theorem Prints.rate (hv : Prints e n v t s) (ht : ∀ i, t i≤z i) :
    Prints e n v z s := Writes.mono hv (fun i => Nat.mul_le_mul_left _ (ht i))

end RangeMode.AG
