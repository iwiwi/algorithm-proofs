module

public import Diameter.Divide.Compute

@[expose] public section

/-!
# A metered greatest common divisor computation
-/

namespace Diameter.Average

open Planar.QCircuit Planar.Credit Meter

variable {Y : Type} {k a : Nat}

def euclid : Nat → Nat → Nat → Meter Nat
  | 0,_,b => ⟨b,1⟩
  | k+1,a,b =>
    if a = 0 then ⟨b,2⟩ else
    let c := b % a
    if c = 0 then ⟨a,5⟩ else
    (euclid k (a % c) c).add 9

theorem shrink {a c : Nat} (p : 0 < c) (l : c ≤ a) : 2*(a%c) ≤ a := by
  by_cases h : 2*c ≤ a
  · have := Nat.mod_lt a p; omega
  have := Nat.mod_le (a-c) c
  rw [Nat.mod_eq_sub_mod l]
  omega

theorem euclid_spec (b : Nat) (small : a < 2^k) :
    (euclid k a b).out = a.gcd b ∧ (euclid k a b).work ≤ 9*k+2 := by
  induction k generalizing a b with
  | zero =>
    have : a = 0 := by omega
    simp [euclid,this]
  | succ k ih =>
    rw [euclid]
    split
    next z => simp [z]
    next ne =>
      dsimp only
      split
      next z => rw [Nat.gcd_rec,z]; simp;omega
      next nz =>
        have l := Nat.mod_lt b (Nat.pos_of_ne_zero ne)
        have p := shrink (Nat.pos_of_ne_zero nz) (Nat.le_of_lt l)
        have s := Nat.pow_succ 2 k
        rw [s] at small
        obtain ⟨t,u⟩ := ih (a:=a%(b%a)) (b%a) (by omega)
        rw [add_out,add_work,t,Nat.gcd_rec a b,Nat.gcd_rec (b%a) a]
        exact ⟨rfl,by omega⟩

def combine (q : Y → Nat) (k : Nat) : List Y → Meter Nat
  | [] => ⟨0,1⟩
  | y::ys =>
    let t := combine q k ys
    (euclid k (q y) t.out).add (t.work+4)

theorem combine_spec (q : Y → Nat) (small : ∀ y, q y < 2^k) (ys : List Y) :
    let t := combine q k ys
    (∀ d, d ∣ t.out ↔ ∀ y ∈ ys, d ∣ q y) ∧ t.work ≤ 1+(9*k+6)*ys.length := by
  induction ys with
  | nil => simp [combine]
  | cons y ys ih =>
    obtain ⟨a,c⟩ := euclid_spec (combine q k ys).out (small y)
    obtain ⟨h,t⟩ := ih
    simp only [combine,add_out,add_work,a,List.length_cons,Nat.mul_succ]
    refine ⟨fun d => ?_,by omega⟩
    simp only [List.forall_mem_cons,← h]
    exact ⟨fun w => ⟨Nat.dvd_trans w (Nat.gcd_dvd_left ..),Nat.dvd_trans w (Nat.gcd_dvd_right ..)⟩,
      fun ⟨l,r⟩ => Nat.dvd_gcd l r⟩

end Diameter.Average
