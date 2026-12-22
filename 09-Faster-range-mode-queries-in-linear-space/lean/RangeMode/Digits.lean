module

public import RangeMode.Product

@[expose] public section

/-! Word-level radix operations for the shared multiplication rule.
The least significant digit is coordinate 0. -/
namespace RangeMode.Digits

def get (r h a : Nat) := a / r^h % r
def ins (r h a d : Nat) := a % r^h + r^h * (d + r * (a / r^h))
def del (r h a : Nat) := a % r^h + r^h * (a / r^h / r)

theorem ins_low {r : Nat} (hr : 0 < r) (h a d : Nat) :
    ins r h a d % r^h = a % r^h := by
  have ht : a % r^h < r^h := Nat.mod_lt a (Nat.pow_pos hr)
  rw [ins, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]

theorem ins_div {r : Nat} (hr : 0 < r) (h a d : Nat) :
    ins r h a d / r^h = d + r * (a / r^h) := by
  have hp : 0 < r^h := Nat.pow_pos hr
  rw [ins, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (Nat.mod_lt a hp), Nat.zero_add]

theorem ins_high {r d : Nat} (hd : d < r) (h a : Nat) :
    ins r h a d / r^(h+1) = a / r^h := by
  have hr := Nat.zero_lt_of_lt hd
  rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, ins_div hr, Nat.add_mul_div_left _ _ hr,
    Nat.div_eq_of_lt hd, Nat.zero_add]

theorem get_ins {r d : Nat} (hd : d < r) (h a : Nat) : get r h (ins r h a d) = d := by
  rw [get, ins_div (Nat.zero_lt_of_lt hd), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]

theorem del_ins {r d : Nat} (hd : d < r) (h a : Nat) : del r h (ins r h a d) = a := by
  rw [del, ins_low (Nat.zero_lt_of_lt hd), Nat.div_div_eq_div_mul,
      ← Nat.pow_succ, ins_high hd, Nat.mod_add_div]

theorem get_other {r h j d e : Nat} (hd : d < r) (he : e < r) (hne : j ≠ h) (a : Nat) :
    get r j (ins r h a d) = get r j (ins r h a e) := by
  have hr := Nat.zero_lt_of_lt hd
  unfold get
  by_cases hj : j < h
  · have dv : r^j * r ∣ r^h := by
      rw [← Nat.pow_succ]; exact Nat.pow_dvd_pow _ hj
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (ins r h a e),
      ← Nat.mod_mod_of_dvd (ins r h a d) dv, ← Nat.mod_mod_of_dvd (ins r h a e) dv,
      ins_low hr, ins_low hr]
  · obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (by omega : h+1 ≤ j)
    rw [ht, Nat.pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul (ins r h a e),
      ins_high hd, ins_high he]

theorem ins_lt {r h m a d : Nat} (hd : d < r) (hh : h ≤ m) (ha : a < r^m) :
    ins r h a d < r^(m+1) := by
  have hr := Nat.zero_lt_of_lt hd
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hh
  rw [show h+t+1 = t+(h+1) by omega, Nat.pow_add, ← Nat.div_lt_iff_lt_mul (Nat.pow_pos hr),
      ins_high hd, Nat.div_lt_iff_lt_mul (Nat.pow_pos hr), Nat.mul_comm, ← Nat.pow_add]
  exact ha

theorem del_lt {r h m a : Nat} (hr : 0 < r) (hh : h ≤ m) (ha : a < r^(m+1)) :
    del r h a < r^m := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hh
  have hp : 0 < r^h := Nat.pow_pos hr
  rw [del, Nat.add_comm h t, Nat.pow_add, ← Nat.div_lt_iff_lt_mul hp,
      Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (Nat.mod_lt a hp), Nat.zero_add,
      Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (Nat.mul_pos hp hr),
      ← Nat.pow_succ, ← Nat.pow_add, show t+(h+1) = h+t+1 by omega]
  exact ha

/-- Encode a pair in row-major order. -/
def pair (n a b : Nat) := a*n + b

theorem pair_fst {n b : Nat} (hb : b < n) (a : Nat) : pair n a b / n = a := by
  rw [pair, Nat.mul_comm, Nat.mul_add_div (Nat.zero_lt_of_lt hb), Nat.div_eq_of_lt hb,
    Nat.add_zero]

theorem pair_snd {n b : Nat} (hb : b < n) (a : Nat) : pair n a b % n = b := by
  rw [pair, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]

theorem pair_lt {m n a b : Nat} (ha : a < m) (hb : b < n) : pair n a b < m*n := by
  rw [← Nat.div_lt_iff_lt_mul (Nat.zero_lt_of_lt hb), pair_fst hb]
  exact ha

end RangeMode.Digits
