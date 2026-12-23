module

public import Two.Bank

@[expose] public section

variable {δ : Nat}

namespace Two

def digit (b : Bool) : Nat := if b then 1 else 0

theorem bits_succ (n : Nat) : Machine.bits n ≤ Machine.bits (n+1 : Nat) :=
  Machine.bits_mono (Nat.le_succ n)

namespace Machine

open Cell

variable {I : Type} {D : Context I} {n : I → Nat} {x : I → Int}

theorem Short.nat (h : Poly D n) : Short D (fun i => (n i : Int)) :=
  h.powTwo.mono (fun i => by rw [Int.natAbs_pow]; exact Nat.le_of_lt (Nat.lt_two_pow_self (n:=n i)))

theorem Short.powLess (h : Poly D n) (a : ∀ i, (x i).natAbs ≤ 2^(n i)) : Short D x :=
  h.powTwo.mono (fun i => by rw [Int.natAbs_pow]; exact a i)

def Fast.digit {a : I → Bool} (h : Fast δ D (fun i => bit (a i))) :
    Word δ D (fun i => Two.digit (a i)) :=
  ⟨h.eq (by intro i; unfold Two.digit bit; split <;> rfl),
    Short.nat ((Poly.const D 1).mono (fun _ => by unfold Two.digit; split <;> omega))⟩

end Machine
end Two
