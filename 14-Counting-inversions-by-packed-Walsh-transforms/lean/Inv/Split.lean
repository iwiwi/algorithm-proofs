module

public import Inv.Basic

@[expose] public section
namespace Inv

/-- A finite sum over the half-open interval from zero to the indicated bound. -/
def total (n : Nat) (f : Nat → Nat) := ((List.range n).map f).sum

@[simp] theorem total_zero (f : Nat → Nat) : total 0 f = 0 := by simp [total]
theorem total_succ (n : Nat) (f : Nat → Nat) : total (n+1) f = total n f + f n := by
  simp [total, List.range_succ]

theorem total_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    total n f = total n g := by
  unfold total
  congr 1
  apply List.map_congr_left
  simpa using h

theorem total_add (n : Nat) (f g : Nat → Nat) :
    total n (fun t => f t + g t) = total n f + total n g := by
  induction n with
  | zero => simp
  | succ n ih => simp only [total_succ, ih]; omega

@[simp] theorem total_nil (n : Nat) : total n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total_succ, ih]

theorem total_one {n a : Nat} (ha : a < n) (x : Nat) :
    total n (fun t => if a = t then x else 0) = x := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [total_succ]
    by_cases h : a = n
    · subst a
      have hh : total n (fun t => if n = t then x else 0) = total n (fun _ => 0) :=
        total_congr (fun i hi => ite_eq_right (by omega))
      rw [hh, total_nil, ite_eq_left rfl, Nat.zero_add]
    · rw [ih (by omega), ite_eq_right h, Nat.add_zero]

theorem pair_map {α β : Type} (f : α → β) (p : β → β → Bool) (xs : List α) :
    pairs p (xs.map f) = pairs (fun x y => p (f x) (f y)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [pairs, List.countP_map, Function.comp_def, ih]

theorem pair_filter {α : Type} (q : α → Bool) (p : α → α → Bool) (xs : List α) :
    pairs p (xs.filter q) = pairs (fun x y => q x && (p x y && q y)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : q x <;> simp [h, pairs, ih, List.countP_filter]

def bit (b : Bool) := if b then 1 else 0

theorem countP_split {α : Type} (p q : α → Bool) (r : Nat → α → Bool) (u : Nat)
    (xs : List α) (h : ∀ x ∈ xs, bit (p x) = bit (q x) + total u (fun t => bit (r t x))) :
    xs.countP p = xs.countP q + total u (fun t => xs.countP (r t)) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    specialize ih (fun y hy => h y (by simp [hy]))
    unfold bit at hx
    simp only [List.countP_cons, total_add]
    omega

theorem pairs_split {α : Type} (p q : α → α → Bool) (r : Nat → α → α → Bool)
    (u : Nat) (xs : List α)
    (h : ∀ x ∈ xs, ∀ y ∈ xs,
      bit (p x y) = bit (q x y) + total u (fun t => bit (r t x y))) :
    pairs p xs = pairs q xs + total u (fun t => pairs (r t) xs) := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    have hx := countP_split (p x) (q x) (fun t => r t x) u xs
      (fun y hy => h x (by simp) y (by simp [hy]))
    specialize ih (fun z hz y hy => h z (by simp [hz]) y (by simp [hy]))
    simp only [pairs, total_add]
    omega

/-- Stable selection of the remainders in a single quotient class. -/
def bucket (xs : List Nat) (b t : Nat) :=
  (xs.filter (fun x => x / b == t)).map (fun x => x % b)

theorem lt_split {x y b : Nat} :
    y < x ↔ y / b < x / b ∨ (y / b = x / b ∧ y % b < x % b) := by
  have hx := Nat.div_add_mod x b
  have hy := Nat.div_add_mod y b
  constructor
  · intro h
    have h' := Nat.div_le_div_right (c := b) (Nat.le_of_lt h)
    rcases Nat.lt_or_eq_of_le h' with hlt|he
    · exact .inl hlt
    · rw [he] at hy
      exact .inr ⟨he, by omega⟩
  · rintro (h | ⟨he,h⟩)
    · exact Nat.lt_of_not_ge (fun hn => Nat.not_le_of_gt h (Nat.div_le_div_right hn))
    · rw [he] at hy
      omega

/-- The high digits decide every unequal-quotient pair. Stable subsequences count the rest. -/
theorem count_split (xs : List Nat) {b u : Nat}
    (hu : ∀ x ∈ xs, x / b < u) :
    count xs = count (xs.map (fun x => x / b)) +
      total u (fun t => count (bucket xs b t)) := by
  unfold count bucket
  simp only [pair_map, pair_filter]
  apply pairs_split
  intro x hx y _
  have e := lt_split (x := x) (y := y) (b := b)
  have ht :
      total u (fun t => bit ((x / b == t) && (decide (y % b < x % b) && (y / b == t)))) =
        bit (decide (y % b < x % b) && (y / b == x / b)) := by
    rw [← total_one (hu x hx) (bit (decide (y % b < x % b) && (y / b == x / b)))]
    apply total_congr
    intro i _
    by_cases h : x / b = i
    · subst i
      simp
    · simp [h, bit]
  rw [ht]
  simp [bit]
  split <;> split <;> split <;> omega

end Inv
