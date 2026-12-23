module

import Fast.Main

/- Each example fixes the expected type independently of any type inferred
from a particular implementation. The Challenge is checked separately. -/

namespace Inv.RAM

example :
    ∃ p : Code, ∀ xs : List Nat, xs.Perm (List.range xs.length) →
      let n := xs.length
      let K := n.log2 + 1
      let H := K.log2 + 1
      let J := min (512*(H.log2.sqrt+1)) (2097152*Nat.pow (H.log2.log2+1) 2)
      let w := 16 * (K + 1)
      let s := 16 * Nat.pow 2 K
      s ≤ 32*(n+1) ∧ 32*s ≤ Nat.pow 2 w ∧
      ∃ out t, Run w s p (init n) (start xs) out t ∧
        out 1 0 = inversions xs ∧
        Nat.pow t 4 * H ≤ Nat.pow (n+1) 4 * Nat.pow K 2 * Nat.pow 2 J := exact_inversion_bound

example :
    ∃ p : Code, ∀ xs : List Nat,
      let n := xs.length
      let K := n.log2 + 1
      let H := K.log2 + 1
      let J := min (512*(H.log2.sqrt+1)) (2097152*Nat.pow (H.log2.log2+1) 2)
      let w := 16 * (K + 1)
      let s := 16 * Nat.pow 2 K
      (∀ y ∈ xs, y < Nat.pow 2 w) →
      s ≤ 32*(n+1) ∧ 32*s ≤ Nat.pow 2 w ∧
      ∃ out t, Run w s p (init n) (start xs) out t ∧
        out 1 0 = inversions xs ∧
        Nat.pow t 4 * H ≤ Nat.pow (n+1) 4 * Nat.pow K 2 * Nat.pow 2 J := exact_word_inversion_bound

example :
    ∃ (p : Code) (c : Nat), p.plain ∧ ∀ xs : List Nat,
      let n := xs.length
      let K := n.log2 + 1
      let H := K.log2 + 1
      let J := min (512*(H.log2.sqrt+1)) (2097152*Nat.pow (H.log2.log2+1) 2)
      let w := 128 * (K + 1)
      let s := 48 * Nat.pow 2 K
      (∀ y ∈ xs, y < Nat.pow 2 (16 * (K+1))) →
      s ≤ 96*(n+1) ∧ 32*s ≤ Nat.pow 2 w ∧
      ∃ out t, Run w s p (init n) (start xs) out t ∧
        out 1 0 = inversions xs ∧
        Nat.pow t 4 * H ≤ c * (Nat.pow (n+1) 4 * Nat.pow K 2 *
          Nat.pow 2 J) := division_free_inversion_bound

example :
    ∃ (p : Code) (c : Nat), p.addShift ∧ ∀ xs : List Nat,
      let n := xs.length
      let K := n.log2 + 1
      let H := K.log2 + 1
      let J := min (512*(H.log2.sqrt+1)) (2097152*Nat.pow (H.log2.log2+1) 2)
      let w := 128 * (K + 1)
      let s := 64 * Nat.pow 2 K
      (∀ y ∈ xs, y < Nat.pow 2 (16 * (K+1))) →
      s ≤ 128*(n+1) ∧ 32*s ≤ Nat.pow 2 w ∧
      ∃ out t, Run w s p (init n) (start xs) out t ∧
        out 1 0 = inversions xs ∧
        Nat.pow t 4 * H ≤ c * (Nat.pow (n+1) 4 * Nat.pow K 2 *
          Nat.pow 2 J) := multiplication_free_inversion_bound

example :
    ∃ p : Code, p.addShift ∧ ∀ q D : Nat, ∃ n₀ : Nat, ∀ xs : List Nat,
      let n := xs.length
      let K := n.log2 + 1
      let H := K.log2 + 1
      let Q := q+1
      n₀ ≤ n → (∀ y ∈ xs, y < Nat.pow 2 (16 * (K+1))) →
      ∃ out t, Run (128*(K+1)) (64*Nat.pow 2 K) p (init n) (start xs) out t ∧
        out 1 0 = inversions xs ∧
        D * Nat.pow t (4*Q) * Nat.pow H Q ≤ Nat.pow (n+1) (4*Q) * Nat.pow K (2*Q) * H := every_fixed_loss

example :
    ∃ p : Code, ∀ xs : List Nat,
      let n := xs.length
      let K := n.log2 + 1
      let H := K.log2 + 1
      let J := min (512*(H.log2.sqrt+1)) (2097152*Nat.pow (H.log2.log2+1) 2)
      let w := 16 * (K + 1)
      let s := 16 * Nat.pow 2 K
      (∀ y ∈ xs, y < Nat.pow 2 w) →
      s ≤ 32*(n+1) ∧ 32*s ≤ Nat.pow 2 w ∧
      ∃ out t, Run w s p (init n) (start xs) out t ∧
        out 1 0 = inversions xs ∧
        (∀ i, i < n → out 9 i = inversionsEndingAt xs i) ∧
        Nat.pow t 4 * H ≤ Nat.pow (n+1) 4 * Nat.pow K 2 * Nat.pow 2 J := exact_word_inversion_vector

example :
    ∃ (p : Code) (c : Nat), p.addShift ∧ ∀ xs : List Nat,
      let n := xs.length
      let K := n.log2 + 1
      let H := K.log2 + 1
      let J := min (512*(H.log2.sqrt+1)) (2097152*Nat.pow (H.log2.log2+1) 2)
      let w := 128 * (K + 1)
      let s := 64 * Nat.pow 2 K
      (∀ y ∈ xs, y < Nat.pow 2 (16 * (K+1))) →
      s ≤ 128*(n+1) ∧ 32*s ≤ Nat.pow 2 w ∧
      ∃ out t, Run w s p (init n) (start xs) out t ∧
        out 1 0 = inversions xs ∧
        (∀ i, i < n → out 9 i = inversionsEndingAt xs i) ∧
        Nat.pow t 4 * H ≤ c * (Nat.pow (n+1) 4 * Nat.pow K 2 *
          Nat.pow 2 J) := multiplication_free_inversion_vector

end Inv.RAM

#print axioms Inv.RAM.exact_inversion_bound
#print axioms Inv.RAM.exact_inversion_execute
#print axioms Fast.Tab.program
#print axioms Fast.Tab.program_run
#print axioms Fast.Tab.time
#print axioms Fast.Scale.closed
#print axioms Fast.Cascade.closed
#print axioms Fast.Cascade.bounded_conjugation
#print axioms Fast.Cascade.Flexible.select
#print axioms Fast.Cascade.Flexible.conjugate
#print axioms Fast.Cascade.marked_cost
#print axioms Fast.Cascade.Separated.encode
#print axioms Fast.Cascade.paired
#print axioms Fast.Cascade.supply
#print axioms Fast.Cascade.complete
#print axioms Fast.Tab.countCode
#print axioms Inv.RAM.Run.sound
#print axioms Inv.RAM.exact_word_inversion_bound
#print axioms Fast.Tab.onWords
#print axioms Fast.Tab.onWords_run
#print axioms Fast.Tab.ranking_run
#print axioms Fast.Tab.wordTime
#print axioms Inv.RAM.division_free_inversion_bound
#print axioms Fast.Arith.compile
#print axioms Fast.Arith.simulate
#print axioms Fast.Arith.divide_eval
#print axioms Fast.Arith.prepare_run
#print axioms Inv.RAM.multiplication_free_inversion_bound
#print axioms Fast.Shift.compile
#print axioms Fast.Shift.simulate
#print axioms Fast.Shift.startup_run
#print axioms Fast.Shift.times_eval
#print axioms Inv.RAM.every_fixed_loss
#print axioms Inv.RAM.exact_word_inversion_vector
#print axioms Inv.RAM.multiplication_free_inversion_vector
#print axioms Fast.Vec.onWords
#print axioms Fast.Vec.onWords_run
#print axioms Fast.Vec.time
#print axioms Fast.Vec.limited
#print axioms Fast.Vec.Accurate.recover
#print axioms Fast.Vec.change_eq
#print axioms Fast.Vec.splitAll_run
#print axioms Inv.RAM.offline_rectangle_bound
#print axioms Fast.Geo.run_bigger
#print axioms Fast.Geo.solve_run
#print axioms Fast.Geo.rectangle
#print axioms Fast.Geo.completed
#print axioms Fast.Geo.add_shift
#print axioms Fast.Geo.natural
