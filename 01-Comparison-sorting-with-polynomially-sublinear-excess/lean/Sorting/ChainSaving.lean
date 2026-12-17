module

public import Sorting.PairCost
public import Sorting.Insertion

@[expose] public section
set_option exponentiation.threshold 5000

/-!
# Leading constant one for insertion at every size

The chain may be arbitrarily long relative to the number of new items.
The elementary part uses the two-item procedure, which avoids losing
almost one bit twice when both insertions are just above a power of two.
-/

namespace Sorting
open Finset
noncomputable section

variable {n j : ℕ} {s : Finset (Fin n)} {P : Promise n}

theorem paired (hs : Known P s) (hj : j = n-s.card) :
    CanSort P (ent n - ent s.card + ((j:ℝ) - ↑(j/2:ℕ)/3)) := by
  induction j using Nat.strong_induction_on generalizing s P with
  | ind j ih =>
    rcases le_or_gt j 1 with h|h
    · apply (binary hs).mono (fun _ h => h)
      rw [show j/2 = 0 by omega,Nat.cast_zero,zero_div,sub_zero,hj,
        Nat.cast_sub (card_le_n _)]
    obtain ⟨x,hx⟩ := outside (show s.card < n by omega)
    have he := card_insert_of_notMem hx
    obtain ⟨y,hy⟩ := outside (show (insert x s).card < n by omega)
    have he' := card_insert_of_notMem hy
    let b := ent n - ent (s.card+2) + (↑(j-2:ℕ) - (↑((j-2)/2:ℕ):ℝ)/3)
    have cont : TwoInsert.Next P (insert y (insert x s)) b := by
      intro Q _ hQ
      have hh := ih (j-2) (by omega) hQ (by omega)
      rw [he',he] at hh
      exact hh
    apply (TwoInsert.pair hs hx hy cont).mono (fun _ h => h)
    have hv : (↑(j/2:ℕ):ℝ) = ↑((j-2)/2:ℕ)+1 := by exact_mod_cast
      (show j/2 = (j-2)/2+1 by omega)
    unfold b
    rw [hv,Nat.cast_sub (show 2 ≤ j by omega),Nat.cast_ofNat]
    linarith only

namespace TwoInsert

theorem twentieth : (10:ℝ)^(1/20 : ℝ) ≤ 9/8 := by
  apply le_of_pow_le_pow_left₀ (n := 20) (by decide) (by norm_num)
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 10)]
  norm_num

end TwoInsert
end
end Sorting
