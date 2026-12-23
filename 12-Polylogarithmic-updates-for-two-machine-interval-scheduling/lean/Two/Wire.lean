module

public import Two.Grow
public import Two.Recurse

@[expose] public section

variable {δ : Nat}

theorem Two.twoPos (n : Nat) : 0 < (2:Int)^n := Int.pow_pos (by decide)

namespace Two.Machine

open Cell

def bit (b : Bool) : Cell := num (if b then 1 else 0)

variable {I J : Type} {D : Context I} {E : Context J} {e : J → I}
  {a b : I → Bool} {m : I → Nat} {P B : I → Int}

theorem bits_pow (n : Nat) : bits ((2:Int)^n) ≤ 2 + n := by
  unfold bits
  have a := logUpper (n:=2^n) (k:=n+1) (by
    have h := Nat.two_pow_pos n
    rw [Nat.pow_succ]; omega) (by omega)
  rw [Int.natAbs_pow]
  exact Nat.add_le_add_left (Nat.le_of_lt_succ a) _

theorem Poly.powTwo (h : Poly D m) : Short D (fun i => 2^(m i)) :=
  Poly.mono ((Poly.const D 2).add h) (fun _ => bits_pow _)

theorem Poly.budget {r : Nat} (h : Poly D m r) : Budget D (fun _ => 1) m r := by
  obtain ⟨k,x⟩ := h
  exact ⟨k,fun i => by simpa using x i⟩

theorem Budget.poly {r : Nat} (h : Budget D (fun _ => 1) m r) : Poly D m r := by
  obtain ⟨k,x⟩ := h
  exact ⟨k,fun i => by simpa using x i⟩

theorem Budget.scale {r : Nat} {n : I → Nat} (h : Poly D n r) :
    Budget D m (fun i => n i * m i) r := by
  obtain ⟨k,u⟩ := h
  exact ⟨k,fun i => Nat.mul_le_mul_right _ (u i)⟩

theorem Budget.enough {r : Nat} {v n : I → Nat} (h : Poly D n r) (e : ∀ i, v i ≤ n i * m i) :
    Budget D m v r := (Budget.scale h).smaller e

def Fast.bitConst (D : Context I) (b : Bool) :
    Fast δ D (fun _ => bit b) := (Word.int _ _).read

def Fast.bitTest (u : Fast δ D (fun i => bit (b i))) :
    Test δ D (fun i => b i = true) :=
  ⟨_,u,fun _ h => by simp [bit,h],fun _ h => by simp [bit,h]⟩

def Test.bit {p : I → Prop} [DecidablePred p] (h : Test δ D p) :
    Fast δ D (fun i => Machine.bit (decide (p i))) :=
  (h.ite (Fast.bitConst D true) (Fast.bitConst D false)).eq
    (fun i => by by_cases e : p i <;> simp [e])

def Fast.bitNot (u : Fast δ D (fun i => bit (b i))) :
    Fast δ D (fun i => bit (!b i)) :=
  ((Fast.bitTest u).neg.bit).eq (fun i => by cases b i <;> rfl)

end Two.Machine
