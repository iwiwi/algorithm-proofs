module

@[expose] public section
namespace Two

/-- Output-sensitive listing scale for a selected occurrences out of s live jobs. -/
def listingSize (s a : Nat) := 1 + a * ((s/(a+1)).log2 + 1)

theorem listing_min (s a : Nat) : a+1 ≤ listingSize s a := by
  rw [listingSize,Nat.mul_succ]; omega

theorem listing_linear (s a : Nat) (h : a ≤ s) : listingSize s a ≤ 2*s+1 := by
  have p := Nat.mul_le_mul (Nat.le_succ a) (Nat.log2_le_self (s/(a+1)))
  have q := Nat.le_trans p (Nat.mul_div_le s (a+1))
  rw [listingSize,Nat.mul_succ]
  omega

end Two
