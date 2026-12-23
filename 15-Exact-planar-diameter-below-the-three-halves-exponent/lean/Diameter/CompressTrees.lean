module

public import Diameter.Round

@[expose] public section

/-!
# Uniform bound for several contraction passes

After sixteen rounds the positive excess over eight times the
missing rows plus two has at least halved. Use one block of sixteen
rounds per bit of the input size.
-/

namespace Diameter.Cluster

variable {D F : Type}

inductive Steps (P : Ports D) : Nat → List (Row D F) → List (Row D F) → Prop where
  | nil {xs} : Steps P 0 xs xs
  | step {xs ys zs n} : Pass P xs ys → Steps P n ys zs → Steps P (n+1) xs zs

variable {P : Ports D} {xs ys zs ts : List (Row D F)} {v : D → Int} {w : D → Meter Int}
    {o : D} {h k fee n : Nat} {f : F}

theorem Pass.valid (a : Pass P xs ys) (p : Proper P k)
    (b : Valid P o (xs++ts)) : Valid P o (ys++ts) := by
  obtain ⟨used,made,rest,e,rfl,comb,_⟩ := a.parts
  have b' := b.perm (e.append_right ts)
  rw [List.append_assoc] at b' ⊢
  exact comb.valid p b'

theorem Steps.valid (a : Steps P n xs ys) (p : Proper P k)
    (b : Valid P o (xs++ts)) : Valid P o (ys++ts) := by
  induction a with
  | nil => exact b
  | step pass _ ih => exact ih (pass.valid p b)

theorem Steps.state (a : Steps P n xs ys) (p : Proper P k)
    (read : reads w v fee) (sk : Balanced P v)
    (b : State P o h w v f (xs++ts)) : State P o (h+3*n) w v f (ys++ts) := by
  induction a generalizing h with
  | nil => simpa using b
  | @step _ _ _ i pass _ ih =>
    rw [show h+3*(i+1) = h+3+3*i by omega]
    exact ih (pass.state p read sk b)

theorem Steps.monotone (a : Steps P n xs ys) : ys.length ≤ xs.length := by
  induction a with
  | nil => exact Nat.le_refl _
  | step pass _ ih => exact Nat.le_trans ih pass.nonexpanding

theorem Steps.telescope (a : Steps P n xs ys) (p : Proper P k)
    (b : Valid P o (xs++ts)) :
    16*ys.length+n*ys.length ≤ 16*xs.length+n*(8*ts.length+2) := by
  induction a with
  | nil => simp
  | @step x y z i pass more ih =>
    have := ih (pass.valid p b)
    have := pass.shrink p b
    have := more.monotone
    have := pass.nonexpanding
    rw [Nat.succ_mul i,Nat.succ_mul i]
    omega

theorem Steps.halve (a : Steps P 16 xs ys) (p : Proper P k)
    (b : Valid P o (xs++ts)) :
    2*ys.length ≤ xs.length + (8*ts.length+2) := by
  have := a.telescope p b
  omega

variable [DecidableEq D]

def contract (P : Ports D) : Nat → List (Row D F) → Meter (List (Row D F))
  | 0, xs => ⟨xs,1⟩
  | n+1, xs => (round P xs).next (contract P n)

theorem contract_spec (p : Proper P k) (b : Valid P o (xs++ts)) (n : Nat) :
    Steps P n xs (contract P n xs).out ∧
      (contract P n xs).work ≤ 1+n*(5+xs.length*(11*k+42)) := by
  induction n generalizing xs with
  | zero => exact ⟨.nil,by simp [contract]⟩
  | succ n ih =>
    obtain ⟨pass,cost⟩ := round_spec p (allowed p b)
    obtain ⟨more,time⟩ := ih (pass.valid p b)
    have a := Nat.mul_le_mul_right (11*k+42) pass.nonexpanding
    have c := Nat.mul_le_mul_left n (Nat.add_le_add_left a 5)
    simp only [contract,Meter.next_out,Meter.next_work,Nat.succ_mul n]
    exact ⟨.step pass more,by omega⟩

def compress (P : Ports D) : Nat → List (Row D F) → Meter (List (Row D F))
  | 0, xs => ⟨xs,1⟩
  | n+1, xs => (contract P 16 xs).next (compress P n)

def labor (k bits : Nat) := 1+bits*(82+16*(11*k+42))

theorem compress_spec (p : Proper P k) (b : Valid P o (xs++ts)) (n : Nat)
    (small : xs.length < 2^n + (8*ts.length+2)) :
    Steps P (16*n) xs (compress P n xs).out ∧
    (compress P n xs).out.length ≤ 8*ts.length+2 ∧
    (compress P n xs).work ≤ 1+n*(82+16*(xs.length*(11*k+42))) := by
  have chain {x y z : List (Row D F)} {i j : Nat} (u : Steps P i x y) (v : Steps P j y z) :
      Steps P (j+i) x z := by
    induction u with
    | nil => exact v
    | step pass _ ih => exact .step pass (ih v)
  induction n generalizing xs with
  | zero =>
    simp only [Nat.pow_zero] at small
    exact ⟨by rw [Nat.mul_zero]; exact .nil,by simp only [compress]; omega,by simp [compress]⟩
  | succ n ih =>
    obtain ⟨steps,time⟩ := contract_spec p b 16
    have := steps.halve p b
    rw [Nat.pow_succ] at small
    obtain ⟨more,size,cost⟩ := ih (steps.valid p b) (by omega)
    have a := Nat.mul_le_mul_right (11*k+42) steps.monotone
    have c := Nat.mul_le_mul_left n (Nat.add_le_add_left (Nat.mul_le_mul_left 16 a) 82)
    simp only [compress,Meter.next_out,Meter.next_work,Nat.succ_mul n,Nat.mul_succ 16 n]
    exact ⟨chain steps more,size,by omega⟩

theorem compress_time (p : Proper P k) (b : Valid P o (xs++ts)) (small : xs.length < 2^n) :
    (compress P n xs).work ≤ (xs.length+1)*labor k n := by
  obtain ⟨_,_,t⟩ := compress_spec p b n (by omega)
  apply Nat.le_trans t
  rw [labor,Nat.succ_mul xs.length,Nat.mul_add xs.length 1,Nat.mul_one,
    Nat.mul_left_comm xs.length n,Nat.mul_add xs.length 82,Nat.mul_left_comm xs.length 16,
    Nat.mul_add n (xs.length*82),Nat.mul_add n 82,Nat.mul_add n 82]
  omega

end Diameter.Cluster
