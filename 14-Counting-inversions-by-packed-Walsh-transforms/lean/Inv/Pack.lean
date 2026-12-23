module

public import Inv.Levels

@[expose] public section
namespace Inv

/-- A logical sequence contains only base-R digits. -/
def Digits (R : Nat) (xs : List Nat) := ∀ x ∈ xs, x < R

variable {R B : Nat} {xs ys : List Nat} {x : Nat}

theorem Digits.nil (R : Nat) : Digits R [] := by simp [Digits]

theorem Digits.cons (hx : x < R) (hs : Digits R xs) : Digits R (x :: xs) := by
  simp [Digits] at *
  exact ⟨hx, hs⟩

theorem Digits.of_cons (hx : Digits R (x :: xs)) : x < R ∧ Digits R xs := by
  simpa [Digits] using hx

theorem Digits.take (hx : Digits R xs) (i : Nat) : Digits R (xs.take i) := by
  intro x h
  apply hx
  rw [← List.take_append_drop i xs]
  exact List.mem_append_left _ h

theorem Digits.drop (hx : Digits R xs) (i : Nat) : Digits R (xs.drop i) := by
  intro x h
  apply hx
  rw [← List.take_append_drop i xs]
  exact List.mem_append_right _ h

theorem Digits.append (hx : Digits R xs) (hy : Digits R ys) : Digits R (xs ++ ys) := by
  intro x hm
  exact (List.mem_append.mp hm).elim (hx x) (hy x)

theorem Digits.low (hx : Digits R xs) (a : Nat) : Digits R (Inv.low a xs) :=
  fun _ h => hx _ (List.mem_filter.mp h).1

theorem Digits.upper (hx : Digits R xs) (a : Nat) : Digits R (Inv.upper a xs) := by
  intro x hm
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hm
  exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (hx y (List.mem_filter.mp hy).1)

theorem upper_append (a : Nat) (xs ys : List Nat) :
    upper a (xs ++ ys) = upper a xs ++ upper a ys := by simp [upper]

@[simp] theorem upper_length (a : Nat) (xs : List Nat) :
    (upper a xs).length = (high a xs).length := List.length_map _

/-- Mathematical little-endian encoding. The machine uses it only on bounded fragments. -/
def pack (R : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => x + R * pack R xs

theorem pack_append (R : Nat) (xs ys : List Nat) :
    pack R (xs ++ ys) = pack R xs + R^xs.length * pack R ys := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih =>
    rw [List.cons_append, pack, ih, Nat.mul_add, pack, List.length_cons,
      Nat.pow_succ', Nat.mul_assoc, Nat.add_assoc]

theorem Digits.pack_lt (hx : Digits R xs) : pack R xs < R ^ xs.length := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih =>
    obtain ⟨h,h'⟩ := hx.of_cons
    have hp := Nat.mul_le_mul_left R (ih h' : pack R xs + 1 ≤ R ^ xs.length)
    rw [Nat.mul_succ] at hp
    rw [pack, List.length_cons, Nat.pow_succ']
    omega

theorem Digits.pack_bound (hx : Digits R xs) (hR : 0 < R) (hl : xs.length ≤ B) :
    pack R xs < R ^ B :=
  Nat.lt_of_lt_of_le hx.pack_lt (Nat.pow_le_pow_right hR hl)

theorem Digits.pack_take (hx : Digits R xs) (hR : 0 < R) (k : Nat) :
    pack R (xs.take k) = pack R xs % R^k := by
  by_cases h : xs.length ≤ k
  · rw [List.take_of_length_le h, Nat.mod_eq_of_lt (hx.pack_bound hR h)]
  have e := pack_append R (xs.take k) (xs.drop k)
  rw [List.take_append_drop, List.length_take, Nat.min_eq_left (by omega)] at e
  have hlt := (hx.take k).pack_bound hR (B := k) (by rw [List.length_take]; omega)
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

theorem Digits.pack_drop (hx : Digits R xs) (hR : 0 < R) (k : Nat) :
    pack R (xs.drop k) = pack R xs / R^k := by
  by_cases h : xs.length ≤ k
  · rw [List.drop_eq_nil_of_le h, Nat.div_eq_of_lt (hx.pack_bound hR h), pack]
  have e := pack_append R (xs.take k) (xs.drop k)
  rw [List.take_append_drop, List.length_take, Nat.min_eq_left (by omega)] at e
  have hlt := (hx.take k).pack_bound hR (B := k) (by rw [List.length_take]; omega)
  rw [e, Nat.add_mul_div_left _ _ (Nat.pow_pos hR), Nat.div_eq_of_lt hlt, Nat.zero_add]

/-- Add a sentinel digit, distinguishing strings with trailing zeroes. -/
def tag (R : Nat) (xs : List Nat) := pack R xs + R^xs.length

theorem tag_cons (x R : Nat) (xs : List Nat) :
    tag R (x :: xs) = x + R * tag R xs := by
  simp [tag, pack, Nat.pow_succ', Nat.mul_add, Nat.add_assoc]

theorem Digits.tag_lt (hx : Digits R xs) (hR : 1 < R) (hl : xs.length ≤ B) :
    tag R xs < R ^ (B+1) := by
  have h := hx.pack_lt
  have he := Nat.pow_le_pow_right (n := R) (by omega) hl
  have hh := Nat.mul_le_mul_left (R^B) (show 2 ≤ R from hR)
  rw [Nat.pow_succ, tag]
  omega

/-- Meaning of a table index. The top digit is ignored and the other digits are returned. -/
def parse (R z : Nat) : List Nat :=
  if _h : 1 < R ∧ R ≤ z then z % R :: parse R (z / R) else []
termination_by z
decreasing_by exact Nat.div_lt_self (by omega) _h.1

theorem parse_digits (R z : Nat) : Digits R (parse R z) := by
  induction z using Nat.strongRecOn with
  | ind z ih =>
    rw [parse]
    split
    · rename_i h
      exact Digits.cons (Nat.mod_lt _ (by omega))
        (ih _ (Nat.div_lt_self (by omega) h.1))
    · exact Digits.nil _

theorem parse_length {z : Nat} (hR : 1 < R) (hz : z < R^(B+1)) :
    (parse R z).length ≤ B := by
  induction B generalizing z with
  | zero =>
    have : z < R := by simpa using hz
    rw [parse, dite_eq_right (by omega)]
    exact Nat.le_refl 0
  | succ B ih =>
    rw [parse]
    split
    · rw [List.length_cons]
      apply Nat.succ_le_succ
      apply ih
      rw [Nat.div_lt_iff_lt_mul (by omega), ← Nat.pow_succ]
      exact hz
    · simp

theorem Digits.parse_tag (hx : Digits R xs) (hR : 1 < R) : parse R (tag R xs) = xs := by
  induction xs with
  | nil =>
    have h : tag R [] = 1 := by simp [tag, pack]
    rw [h, parse, dite_eq_right (by omega)]
  | cons x xs ih =>
    obtain ⟨h,h'⟩ := hx.of_cons
    have h1 : 0 < tag R xs := by unfold tag; have := Nat.pow_pos (n := xs.length) (show 0 < R by omega); omega
    have h2 := Nat.mul_le_mul_left R h1
    rw [Nat.mul_one] at h2
    rw [tag_cons, parse, dite_eq_left ⟨hR, by omega⟩, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt h, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h,
        Nat.zero_add, ih h']

end Inv
