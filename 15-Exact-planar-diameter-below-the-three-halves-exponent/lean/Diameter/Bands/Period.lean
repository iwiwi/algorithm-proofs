module

public import Diameter.Bands.Problem
public import Diameter.Meter

@[expose] public section

/-!
# Closing the gaps between consecutive intervals

The unused part of each period maps to a plateau. This keeps the
operation monotone and 1-Lipschitz even on arbitrary arc lengths.
-/

namespace Diameter.Bands

def narrow (p r b x : Int) :=
  r*((x+b)/p) + min (r-1) ((x+b)%p) - b

def widen (p r b y : Int) :=
  y + (p-r)*((y+b)/r)

def Valid (ss : Scales) := ∀ t ∈ ss,
  0 ≤ t.2.2 ∧ 3*t.2.2 < t.2.1 ∧ t.2.1 ≤ t.1

variable {p r b k e x y z : Int} {ss : Scales}

theorem quotient (_a : 0 ≤ b) (h : 3*b < p) (l : -b ≤ e) (u : e ≤ b) (k : Int) :
    (p*k+e+b)/p = k ∧ (p*k+e+b)%p = e+b := by
  have t : (p*k+e+b)/p = k := by
    rw [Int.add_assoc,Int.mul_add_ediv_left _ _ (by omega),
      Int.ediv_eq_zero_of_lt (by omega) (by omega),Int.add_zero]
  rw [Int.emod_def,t]
  omega

theorem on_band (a : 0 ≤ b) (h : 3*b < r) (j : r ≤ p)
    (l : -b ≤ e) (u : e ≤ b) (k : Int) :
    narrow p r b (p*k+e) = r*k+e ∧ widen p r b (r*k+e) = p*k+e := by
  obtain ⟨i,t⟩ := quotient a (Int.lt_of_lt_of_le h j) l u k
  unfold narrow widen
  rw [i,t,(quotient a h l u k).1,Int.sub_mul]
  omega

theorem gap (a : 0 ≤ b) (h : 3*b < r) (j : r ≤ p) (o : x ≤ y) :
    narrow p r b x ≤ narrow p r b y ∧
    narrow p r b y - narrow p r b x ≤ y - x := by
  have pos : 0 < p := by omega
  have u := Int.emod_nonneg (x+b) (Int.ne_of_gt pos)
  have v := Int.emod_nonneg (y+b) (Int.ne_of_gt pos)
  have t := Int.emod_lt_of_pos (x+b) pos
  have w := Int.emod_lt_of_pos (y+b) pos
  have m := Int.emod_def (x+b) p
  have n := Int.emod_def (y+b) p
  have s := Int.ediv_le_ediv pos (show x+b ≤ y+b by omega)
  unfold narrow
  by_cases eq : (x+b)/p = (y+b)/p
  · rw [eq] at m ⊢
    omega
  have lt : (x+b)/p+1 ≤ (y+b)/p := by omega
  have e := Int.mul_le_mul_of_nonneg_left lt (show 0 ≤ r by omega)
  have f := Int.mul_le_mul_of_nonneg_left lt (show 0 ≤ p-r by omega)
  rw [Int.mul_add,Int.mul_one] at e f
  rw [Int.sub_mul,Int.sub_mul] at f
  omega

theorem zero (a : 0 ≤ b) (h : 3*b < r) (j : r ≤ p) :
    narrow p r b 0 = 0 := by
  simpa using (on_band a h j (e:=0) (by omega) a 0).1

theorem contract (a : 0 ≤ b) (h : 3*b < r) (j : r ≤ p) (x : Int) :
    (narrow p r b x).natAbs ≤ x.natAbs := by
  have z := zero a h j
  rcases Int.le_total x 0 with t|t <;> have := gap a h j t <;> omega

theorem sign (a : 0 ≤ b) (h : 3*b < r) (j : r ≤ p)
    (l : -(3*b) ≤ e) (u : e ≤ 3*b) (k : Int) :
    (p*k+e ≤ 0 ↔ r*k+e ≤ 0) ∧ (p*k+e = 0 ↔ r*k+e = 0) := by
  rcases Int.lt_trichotomy k 0 with t|t|t
  · have x := Int.mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) (show 0 ≤ p by omega)
    have y := Int.mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) (show 0 ≤ r by omega)
    rw [Int.mul_neg_one] at x y
    omega
  · simp [t]
  have x := Int.mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) (show 0 ≤ p by omega)
  have y := Int.mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) (show 0 ≤ r by omega)
  rw [Int.mul_one] at x y
  omega

end Diameter.Bands
