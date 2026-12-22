module

public import RangeMode.AgStackBuilder

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Probe

variable {I : Type} {e : Env I} {m d t : I → Nat}

def rounds (m d t : Nat) := steps m (d+t)+d

theorem Writes.scan {v : I → Nat → Tape} (hm : Know e m) (hd : Know e d)
    (base : Access e m (fun i => v i 0) t)
    (next : ∀ {J : Type} {g : Env J} {f : J → I} {j k : J → Nat},
      Refines e g f → Know g j → (∀ i, j i<d (f i)) →
      Cached g (fun i => m (f i)) (fun i l => (v (f i) (j i) l : Int)) →
      Know g k → (∀ i, k i<m (f i)) →
      Know g (fun i => v (f i) (j i+1) (k i))) :
    Writes e m (fun i k => (v i (d i) k : Int))
      (fun i => rounds (m i) (d i) (t i)) (fun i => 2*m i+1) := by
  have hw := Writes.iterate (r:=fun i j l => (v i j l : Int))
    (z:=fun i => 2*m i+1) (b:=fun _ => 0) (τ:=fun i _ => m i)
    hd (Writes.nat hm base) (fun _ => Nat.le_refl _)
    (fun hf hj hi hc =>
      Writes.constant (hm.pull hf) ⟨fun hp hk hl =>
        next (hf.trans hp) (hj.pull hp) (fun _ => hi _) (hc.pull hp) hk hl⟩)
  apply hw.atTime 3
  intro i
  rw [total_const]
  simp only [rounds,steps,Nat.mul_add,Nat.mul_one,Nat.mul_comm (d i) (m i)]
  omega

end RangeMode.AG
