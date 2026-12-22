module

public import Interval.LiveHost

@[expose] public section

namespace Interval.Live
open Direct
open OrderedKeys (Token Tree Slots finish)
variable {τ : Domain}

namespace Eval

/-- Cap the requested depth by the bit length of the capacity.
The loop stops even if an overly generous width was supplied. -/
def width (n : Nat) : Nat → Proc Nat
  | 0 => .pure 0
  | d+1 =>
    if n = 0 then .pure 0
    else
      let a := width (n/2) d
      ⟨a.value+1,call a.code⟩

def bits (n : Nat) := if n = 0 then 0 else n.log2+1

theorem bits_step {n : Nat} (p : n ≠ 0) : bits n = bits (n/2) + 1 := by
  unfold bits
  rw [ite_eq_right p,Nat.log2_def]
  by_cases z : 2 ≤ n
  · rw [ite_eq_left z,ite_eq_right (by omega : n/2 ≠ 0)]
  · rw [ite_eq_right z,ite_eq_left (by omega : n/2 = 0)]

theorem width_ok (n d : Nat) :
    Exact (width n d) (min d (bits n)) (min d (bits n)+1) (min d (bits n)+1) := by
  induction d generalizing n with
  | zero =>
    simp only [Nat.zero_min]
    exact ⟨rfl,rfl,Nat.le_refl _⟩
  | succ d ih =>
    rw [width]
    split
    next z =>
      have e : bits n = 0 := ite_eq_left z
      rw [e,Nat.min_zero]
      exact ⟨rfl,rfl,Nat.le_refl _⟩
    next p =>
      have e := bits_step p
      obtain ⟨a,b,c⟩ := ih (n/2)
      rw [e]
      exact ⟨by simp only [a]; omega,by simp only [call_time,b]; omega,
        by simp only [call_high]; omega⟩

def param (w : Params) : Proc Params :=
  let z := width w.n w.w
  ⟨⟨w.n,z.value,w.pos,by
    have e := (width_ok w.n w.w).eq
    rw [bits,ite_eq_right (Nat.ne_of_gt w.pos)] at e
    rw [show z.value = _ from e]
    exact (effective w).fits⟩,z.code⟩

theorem param_ok (w : Params) : Exact (param w) (effective w)
    (line (effective w)) (line (effective w)) := by
  obtain ⟨e,t,h⟩ := width_ok w.n w.w
  simp only [bits,ite_eq_right (Nat.ne_of_gt w.pos)] at e t h
  exact ⟨by simp only [param,e,effective],t,h⟩

theorem automatic (n : Nat) (p : 0 < n) :
    effective (byCapacity n p) = byCapacity n p ∧
      line (byCapacity n p) = n.log2+2 := by
  simp [effective,byCapacity,line]

end Eval
end Interval.Live
