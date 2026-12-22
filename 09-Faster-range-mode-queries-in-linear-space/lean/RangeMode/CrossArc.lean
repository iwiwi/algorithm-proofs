module

public import RangeMode.DeepResult

@[expose] public section

namespace RangeMode.Cross
open Probe Packed Thin Digits Deep

/-- For the cyclic labels the carry of three summands is 0, 1 or 2. -/
def tint (C R z x : Nat) := z*x/C%R
def likely (R a b u v : Nat) :=
  decide (∃ i : Fin 3, (a+u+v+i.val)%R = b)

theorem composed {C : Nat} (hc : 0 < C) (R z x t f : Nat) :
    likely R (tint C R z x) (tint C R z (x+t+f)) (tint C R z t) (tint C R z f) := by
  have hh : ∃ i : Fin 3, z*(x+t+f)/C = z*x/C+z*t/C+z*f/C+i.val := by
    rw [Nat.mul_add,Nat.mul_add,Nat.add_div hc,Nat.add_div hc]
    split <;> split
    · exact ⟨2,by change _ = _+2; omega⟩
    · exact ⟨1,by change _ = _+1; omega⟩
    · exact ⟨1,by change _ = _+1; omega⟩
    · exact ⟨0,by change _ = _+0; omega⟩
  obtain ⟨i,hi⟩ := hh
  unfold likely tint
  apply decide_eq_true; refine ⟨i,?_⟩
  rw [hi]
  apply Nat.add_mod_eq_add_mod_right
  rw [Nat.add_mod_mod]
  apply Nat.add_mod_eq_add_mod_right
  rw [Nat.add_mod_mod,Nat.mod_add_mod]

/-- An arc event can be counted by two ordinary integer floor sums. -/
def arcEvent (C R d z : Nat) := decide (0 < d ∧ (z*d+3*C)%(C*R) < 6*C)

theorem contact {C R a b i j : Nat} (hc : 0 < C) (hi : i < 3) (hj : j < 3)
    (h : (a/C+i)%R = (b/C+j)%R) (hab : b ≤ a) :
    (a-b+3*C)%(C*R) < 6*C := by
  let p := (a/C+i)/R
  let q := (b/C+j)/R
  have ha := Nat.mod_add_div a C
  have hb := Nat.mod_add_div b C
  have hm := Nat.mod_lt a hc
  have hn := Nat.mod_lt b hc
  have hk := Nat.mod_add_div (a/C+i) R
  have hl := Nat.mod_add_div (b/C+j) R
  rw [h] at hk
  have h1 := congrArg (C*·) hk
  have h2 := congrArg (C*·) hl
  simp only [Nat.mul_add,← Nat.mul_assoc] at h1 h2
  have hii := Nat.mul_le_mul_left C (show i ≤ 2 by omega)
  have hjj := Nat.mul_le_mul_left C (show j ≤ 2 by omega)
  let r := a%C+C*j+3*C-(b%C+C*i)
  have he : a-b+3*C+C*R*q = r+C*R*p := by unfold r p q; omega
  rw [← Nat.add_mul_mod_self_left _ _ q,he,Nat.add_mul_mod_self_left]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by unfold r; omega)

def gap (x y : Nat) := x-y+(y-x)
def clash (C R z x y : Nat) := arcEvent C R (gap x y) z

theorem clash_of {C R z x y i j : Nat} (hc : 0 < C)
    (hi : i < 3) (hj : j < 3) (h : (z*x/C+i)%R = (z*y/C+j)%R) (hn : x ≠ y) :
    clash C R z x y := by
  unfold clash arcEvent gap
  apply decide_eq_true
  refine ⟨by omega,?_⟩
  by_cases he : y ≤ x
  · rw [Nat.sub_eq_zero_of_le he,Nat.add_zero,Nat.mul_sub]
    exact contact hc hi hj h (Nat.mul_le_mul_left z he)
  · have hx : x ≤ y := by omega
    rw [Nat.sub_eq_zero_of_le hx,Nat.zero_add,Nat.mul_sub]
    exact contact hc hj hi h.symm (Nat.mul_le_mul_left z hx)

theorem id_clash {C R z x y : Nat} (hc : 0 < C)
    (h : tint C R z x = tint C R z y) (hn : x ≠ y) : clash C R z x y :=
  clash_of hc (by decide : 0 < 3) (by decide : 0 < 3) h hn

theorem false_clash {C R z x y t f : Nat} (hc : 0 < C)
    (h : likely R (tint C R z x) (tint C R z y) (tint C R z t) (tint C R z f))
    (hn : x+t+f ≠ y) : clash C R z (x+t+f) y := by
  obtain ⟨i,hi⟩ := of_decide_eq_true (composed hc R z x t f)
  obtain ⟨j,hj⟩ := of_decide_eq_true h
  apply clash_of hc j.isLt i.isLt _ hn
  unfold tint at hi hj
  rw [← Nat.mod_add_mod _ R j.val,← Nat.mod_add_mod (z*y/C) R i.val,← hi,← hj,
      Nat.mod_add_mod,Nat.mod_add_mod,Nat.add_right_comm _ i.val j.val]

end RangeMode.Cross
