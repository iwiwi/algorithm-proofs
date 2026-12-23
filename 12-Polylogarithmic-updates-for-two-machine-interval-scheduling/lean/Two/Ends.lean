module

public import Two.StreamMore

@[expose] public section

namespace Two

variable {P x y z : Int} {f : Int → Int}

/-- Last point of a single fiber, and the next larger output. -/
def tip (P : Int) (f : Int → Int) (x : Int) := adj P f (f x)
def nextOut (P : Int) (f : Int → Int) (z : Int) := f (adj P f z+1)

theorem tip_above (hp : 0 < P) (h : Circle P f) (x : Int) : x ≤ tip P f x :=
  (adj_le hp h _ _).mpr (Int.le_refl _)

theorem tip_eq (hp : 0 < P) (h : Circle P f) (x : Int) : f (tip P f x) = f x :=
  Int.le_antisymm (adj_at hp h _) (h.mono (tip_above hp h _))

theorem nextOut_le (hp : 0 < P) (a : Circle P f) (e : z < f x) :
    nextOut P f z ≤ f x := by
  have := adj_le hp a x z
  exact a.mono (by omega)

theorem out_gap (hp : 0 < P) (a : Circle P f) (x : Int) :
    f x < nextOut P f (f x) ∧ nextOut P f (f x) ≤ f x + P := by
  have u := a.shift x P (Int.dvd_refl P)
  exact ⟨adj_next hp a _,Int.le_trans (nextOut_le hp a
    (show f x < f (x+P) by omega)) (Int.le_of_eq u)⟩

theorem next_same (hp : 0 < P) (h : Circle P f) (x : Int)
    (e : nextOut P f (f x) % P = f x % P) (y : Int) : f y % P = f x % P := by
  let d := off P (f x+P) (f y)
  have hd : P ∣ d := off_dvd ..
  have w := h.shift y (-d) (Int.dvd_neg.mpr hd)
  have a := turn_bounds hp (f x+P) (f y)
  have b : f x < f (y+ -d) ∧ f (y+ -d) ≤ f x+P := by
    unfold d off at *; omega
  have := out_gap hp h x
  have v := Int.le_of_dvd (show 0 < nextOut P f (f x) - f x by omega) (div_diff.mpr e)
  have k := nextOut_le hp h b.1
  have z : f (y+ -d) = f x+P := by omega
  rw [← shift_mod (f y) (Int.dvd_neg.mpr hd),← w,z,shift_mod _ (Int.dvd_refl P)]

end Two
