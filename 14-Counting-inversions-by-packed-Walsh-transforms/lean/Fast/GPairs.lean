module

public import Fast.GOrder

@[expose] public section
namespace Fast.Geo
open Inv Inv.RAM Fast.Tab

def key (n r : ℕ) (mask : Bool) (y : Tape) (i : ℕ) :=
  if mask = true ∧ i < r then 0 else n-y i

def countAt (n r : ℕ) (mask : Bool) (x y : Tape) (j : ℕ) :=
  total n fun i => if x i < x j then
    (if key n r mask y j < key n r mask y i then 1 else 0) else 0

/-- Count points satisfying the two bounds of a given corner. -/
def corner (r : ℕ) (s t : Bool) (x y : Tape) (j : ℕ) :=
  total r fun i => if passes s (x i) (x j) ∧ passes t (y i) (y j) then 1 else 0

variable {n i j r : ℕ} {x y X Y a : Tape} {s t : Bool}

theorem countAt_le (n r : ℕ) (mask : Bool) (x y : Tape) (j : ℕ) :
    countAt n r mask x y j ≤ n :=
  (total_mono (g:=fun _ => 1) (by intros; split_ifs <;> omega)).trans (by rw [total_const,mul_one])

theorem corner_le (r : ℕ) (s t : Bool) (x y : Tape) (j : ℕ) :
    corner r s t x y j ≤ r :=
  (total_mono (g:=fun _ => 1) (by intros; split <;> omega)).trans (by rw [total_const,mul_one])

theorem permute_total (h : Listing n x) (a : Tape) :
    total n a = total n (a ∘ x) := by
  have := (h.perm.map a).sum_eq
  simpa [indices,total] using this.symm

theorem cutoff (a : Tape) (h : j ≤ n) :
    total j a = total n fun i => if i < j then a i else 0 := by
  induction n, h using Nat.le_induction with
  | base => exact total_congr fun i hi => (ite_eq_left hi).symm
  | succ n h ih => rw [total_succ,ite_eq_right h.not_gt,Nat.add_zero,ih]

/-- Reorder the input by its first-coordinate rank. -/
theorem values (hx : Listing n X) (Y : Tape) (r : ℕ) (mask : Bool) :
    ∃ a, Bounded n a ∧ ∀ i, i < n → a (X i) = key n r mask Y i := by
  have h (i : ℕ) : ∃ j, i < n → j < n ∧ X j=i := by
    by_cases hi : i < n
    · obtain ⟨j,l,e⟩ := hx.surj i hi; exact ⟨j,fun _ => ⟨l,e⟩⟩
    exact ⟨0,fun e => (hi e).elim⟩
  choose inv hi using h
  refine ⟨key n r mask Y ∘ inv,?_,?_⟩
  · intro i _
    apply (scale n).small
    have := Inv.Scale.nlt n
    simp only [Function.comp_apply,key]
    split <;> omega
  intro i hl
  obtain ⟨l,e⟩ := hi (X i) (hx.range _ hl)
  simp [hx.inj _ l _ hl e]

theorem to_count (hx : Listing n X) (h : ∀ i, i < n → a (X i) = key n r s Y i)
    (hj : j < n) : above a (X j) = countAt n r s X Y j := by
  rw [above,cutoff _ (hx.range _ hj).le,permute_total hx]
  apply total_congr
  intro i hi
  simp only [Function.comp_apply,h i hi,h j hj]

/-- The second run sets every red key to zero. At a query, it counts exactly
the earlier blue points that the first run included. -/
theorem recover (hx : Order n r x s X) (hy : Order n r y t Y)
    (hj : r ≤ j) (hl : j < n) :
    countAt n r false X Y j - countAt n r true X Y j = corner r s t x y j := by
  have h : countAt n r false X Y j =
      countAt n r true X Y j + corner r s t x y j := by
    rw [corner,cutoff _ (hj.trans hl.le),countAt,countAt,← total_add]
    apply total_congr
    intro i hi
    by_cases e : i < r
    · have cx := hx.cross _ _ e hj hl
      have cy := hy.cross _ _ e hj hl
      have := hy.range i hi
      have := hy.range j hl
      simp only [key,Bool.false_eq_true,false_and,ite_false,true_and,e,ite_true,
        hj.not_gt]
      split_ifs <;> omega
    simp [key,e,hj.not_gt]
  omega

end Fast.Geo
