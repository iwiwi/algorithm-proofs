module

public import Convolution.Sums

@[expose] public section
set_option autoImplicit false

/-! The transform acts by translations on a cyclic array. Reading a
difference across the two halves gives the cancellation law needed
for interpolation, without a division in the coefficient ring. -/

namespace MSSC.Shifts

def opposite (u : Nat) (f : Nat → Int) (z : Nat) :=
  f (z % (2*u)) - f ((z+u) % (2*u))

theorem flip (u : Nat) (f : Nat → Int) (z : Nat) :
    opposite u f (z+u) = -opposite u f z := by
  unfold opposite
  rw [show z+u+u = z+2*u by omega,Nat.add_mod_right]
  omega

theorem jump (u : Nat) (f : Nat → Int) (z j : Nat) :
    opposite u f (z + j*u) =
    if j%2=0 then opposite u f z else -opposite u f z := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul,← Nat.add_assoc,flip,ih]
    split <;> split <;> omega

theorem twice (h : Nat) (v : Nat → Int) :
    total (List.range (2*h)) v =
      total (List.range h) v + total (List.range h) (fun i => v (h+i)) := by
  rw [Nat.two_mul,List.range_add,total_append,total_map]

theorem orthogonal (d s u : Nat) (hu : 2^d*s=2*u) (f : Nat → Int) (t z : Nat) :
    total (List.range (2^d)) (fun i => opposite u f (z + i*t*s)) =
      if t % 2^d = 0 then (2^d:Int) * opposite u f z else 0 := by
  induction d generalizing t s with
  | zero => simp [List.range_succ,Nat.mod_one]
  | succ d ih =>
    rw [Nat.pow_succ', Nat.mul_assoc] at hu
    have he : 2^d*s = u := by omega
    rw [Nat.pow_succ', twice]
    have hr (i : Nat) :
        z + (2^d+i)*t*s = z + i*t*s + t*u := by
      rw [← he]
      simp only [Nat.add_mul]
      ac_rfl
    simp only [hr,jump]
    by_cases h : t%2=0
    · simp only [h,↓reduceIte]
      let r := t/2
      have e : t = r*2 := by unfold r; omega
      have er : t%(2*2^d)=0 ↔ r%2^d=0 := by
        rw [e, Nat.mul_comm r, Nat.mul_mod_mul_left]; omega
      have hmul (i) : i*t*s = i*r*(2*s) := by rw [e]; ac_rfl
      have h' : 2^d*(2*s)=2*u := by rw [← he]; ac_rfl
      simp only [hmul,ih (2*s) h' r,er,Int.pow_succ',Int.mul_assoc]
      split <;> omega
    · have hh : t%(2*2^d)≠0 := by
        intro ht
        obtain ⟨j,hj⟩ := Nat.dvd_of_mod_eq_zero ht
        apply h
        rw [hj,Nat.mul_assoc,Nat.mul_mod_right]
      simp only [h,hh,↓reduceIte]
      have neg (l : List Nat) (a : Nat → Int) :
          total l (fun i => -(a i)) = -total l a := by
        induction l <;> simp [*] <;> omega
      rw [neg]; omega

end MSSC.Shifts
