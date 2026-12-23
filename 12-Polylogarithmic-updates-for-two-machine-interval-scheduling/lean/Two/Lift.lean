module

public import Two.Greedy

@[expose] public section

/-!
# Integer lifts of circular maps

The period is larger than the time keys. Subtracting one period records one
acceptance without changing the represented time.
-/

namespace Two

variable {P : Int}

/-- A nondecreasing map that commutes with translation by periods. -/
structure Lift (P : Int) (f : Int → Int) : Prop where
  mono : ∀ {x y}, x ≤ y → f x ≤ f y
  shift : ∀ x d, P ∣ d → f (x+d) = f x + d
  down : ∀ x, f x ≤ x

theorem Lift.id : Lift P (fun x => x) := ⟨fun h => h, fun _ _ _ => rfl, fun _ => Int.le_refl _⟩

theorem Lift.trans {f g : Int → Int} (hf : Lift P f) (hg : Lift P g) :
    Lift P (fun x => g (f x)) where
  mono h := hg.mono (hf.mono h)
  shift x d hd := by rw [hf.shift _ _ hd, hg.shift _ _ hd]
  down x := Int.le_trans (hg.down _) (hf.down _)

theorem div_diff {a b : Int} : P ∣ a-b ↔ a%P = b%P :=
  Int.dvd_iff_emod_eq_zero.trans Int.emod_eq_emod_iff_emod_sub_eq_zero.symm

theorem shift_mod {d : Int} (x : Int) (h : P ∣ d) : (x+d)%P = x%P := by
  obtain ⟨k,rfl⟩ := h
  exact Int.add_mul_emod_self_left _ _ _

theorem Lift.same {f : Int → Int} (hf : Lift P f) {a b : Int}
    (h : a%P = b%P) : f a = f b + (a - b) := by
  simpa only [show b + (a - b) = a by omega] using hf.shift b (a-b) (div_diff.mpr h)

theorem Lift.congr {f : Int → Int} (hf : Lift P f) {a b : Int}
    (h : a%P = b%P) : f a % P = f b % P := by
  rw [hf.same h, shift_mod _ (div_diff.mpr h)]

theorem Lift.window {f : Int → Int} (hf : Lift P f) {x y : Int} (hp : 0 < P)
    (eq : f x = f y) : y-P < x ∧ x < y+P := by
  have a := hf.shift x P (Int.dvd_refl P)
  have b := hf.shift y P (Int.dvd_refl P)
  constructor
  · by_cases h : x+P ≤ y
    · have := hf.mono h
      omega
    · omega
  · by_cases h : y+P ≤ x
    · have := hf.mono h
      omega
    · omega

/-- The copy of x in the turn ending at b. -/
def turn (P b x : Int) := b - (b-x)%P

def off (P b x : Int) := x - turn P b x

theorem turn_bounds (h : 0 < P) (b x : Int) : b-P < turn P b x ∧ turn P b x ≤ b := by
  have := Int.emod_lt_of_pos (b-x) h
  have := Int.emod_nonneg (b-x) (by omega : P ≠ 0)
  unfold turn
  omega

theorem turn_mod (P b x : Int) : turn P b x % P = x%P := by
  unfold turn
  rw [Int.sub_emod_emod, show b - (b-x) = x by omega]

theorem off_dvd (P b x : Int) : P ∣ off P b x :=
  div_diff.mpr (turn_mod P b x).symm

theorem turn_eq {b x : Int} (low : b-P < x) (high : x ≤ b) : turn P b x = x := by
  unfold turn
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem turn_same {x y : Int} (b : Int) (h : x%P = y%P) : turn P b x = turn P b y := by
  unfold turn
  rw [Int.sub_emod, Int.sub_emod b y, h]

theorem off_order {x y : Int} (h : 0 < P) (b : Int) (le : x ≤ y) :
    off P b x = off P b y ∨ off P b x + P ≤ off P b y := by
  have hx := turn_bounds h b x
  have hy := turn_bounds h b y
  have h1 := Int.dvd_sub (off_dvd P b x) (off_dvd P b y)
  have h2 := Int.dvd_sub (off_dvd P b y) (off_dvd P b x)
  by_cases a : off P b x = off P b y
  · exact .inl a
  by_cases c : off P b x < off P b y
  · have := Int.le_of_dvd (by omega) h2
    exact .inr (by omega)
  · have m := Int.le_of_dvd (by omega) h1
    unfold off at m
    omega

/-- Move the right end of each copy of the closed interval [a,b] to a.
Every input in that interval is sent to the same value. -/
def gate (P a b x : Int) : Int := min (turn P b x) a + off P b x

theorem lift_gate {a b : Int} (h : 0 < P) (low : b-P < a) :
    Lift P (gate P a b) where
  mono {x y} le := by
    rcases off_order h b le with e|e
    · unfold gate off at *
      omega
    · have := turn_bounds h b x
      have := turn_bounds h b y
      unfold gate
      omega
  shift x d hd := by
    unfold gate off
    rw [turn_same b (shift_mod x hd)]
    omega
  down x := by unfold gate off; omega

theorem gate_idle {a b x : Int} (h : turn P b x ≤ a) : gate P a b x = x := by
  unfold gate off
  omega

theorem gate_hit {a b x : Int} (h : a ≤ turn P b x) :
    gate P a b x = a + off P b x := by unfold gate; omega

theorem gate_cong {a b x : Int} (h : a ≤ turn P b x) :
    gate P a b x % P = a%P := by rw [gate_hit h,shift_mod _ (off_dvd ..)]

theorem gate_or (P a b x : Int) : gate P a b x = x ∨ gate P a b x % P = a%P := by
  rcases Int.le_total (turn P b x) a with h|h
  · exact .inl (gate_idle h)
  · exact .inr (gate_cong h)

/-- Carry a second token when the distinguished one enters at p. -/
def spare (P a b p x : Int) : Int := gate P (max a (turn P b p)) b x

theorem lift_spare {a b : Int} (h : 0 < P) (p : Int) :
    Lift P (spare P a b p) :=
  lift_gate h (by have := turn_bounds h b p; omega)

theorem gate_le_spare (P a b p x : Int) : gate P a b x ≤ spare P a b p x := by
  unfold spare gate
  omega

theorem spare_same {p q : Int} (a b : Int) (e : p%P = q%P) :
    spare P a b p = spare P a b q := by
  unfold spare
  rw [turn_same b e]

theorem spare_sep {a b p x : Int}
    (h : gate P a b p % P ≠ gate P a b x % P) :
    spare P a b p x = gate P a b x := by
  by_cases m : turn P b p ≤ a
  · unfold spare
    rw [Int.max_eq_left m]
  · have s : turn P b x < a := by
      apply Int.lt_of_not_ge
      intro k
      exact h ((gate_cong (show a ≤ turn P b p by omega)).trans (gate_cong k).symm)
    unfold spare gate
    omega

theorem merge_bounds {a b p x : Int} (h : 0 < P) (low : b-P < a)
    (le : x < p) (eq : gate P a b x = gate P a b p) :
    off P b x = off P b p ∧ a ≤ turn P b x ∧ turn P b x < turn P b p := by
  have hx := turn_bounds h b x
  have hy := turn_bounds h b p
  rcases off_order h b (Int.le_of_lt le) with e|e
  · unfold gate off at *
    omega
  · unfold gate at eq
    omega

theorem spare_merge {a b p x y : Int} (h : 0 < P) (low : b-P < a)
    (le : x < p) (eq : gate P a b x = gate P a b p)
    (hxy : x ≤ y) (hyp : y ≤ p) :
    spare P a b p x = x ∧ spare P a b x y = x := by
  have m := merge_bounds h low le eq
  have o : off P b x = off P b y := by
    have := off_order h b hxy
    have := off_order h b hyp
    omega
  unfold spare gate off at *
  omega

end Two
