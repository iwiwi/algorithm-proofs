module

public import RangeMode.AgWriteRows

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Probe Ladder

def offsets (w : Tape) : Mem := fun i => total i w

def directory (m : Tape) (d j : Nat) (w : Tape) :=
  paint m d (2*j) (coded (offsets w))

def growing (m : Tape) (h d n : Nat) (w : Tape) (v : Nat → Mem) (j : Nat) :=
  outcome (directory m d j w) h (d+2*n) (total j w) (Ladder.concat w v j)

theorem growing_start (m : Tape) (h d n : Nat) (w : Tape) (v : Nat → Mem) :
    growing m h d n w v 0 = put m h 0 := by
  simp [growing,directory,outcome,total,paint_zero]

theorem offsets_even (w : Tape) (j : Nat) : coded (offsets w) (2*j)=total j w := by
  simp [coded,offsets,Nat.mul_div_cancel_left _ (by decide : 0<2)]

theorem offsets_odd (w : Tape) (j : Nat) : coded (offsets w) (2*j+1)=0 := by
  unfold coded
  rw [ite_eq_right (by omega)]
  simp [sign,offsets]; exact ite_eq_right (by omega)

theorem directory_push (m : Tape) (d j : Nat) (w : Tape) (hz : m (d+(2*j+1))=0) :
    put (directory m d j w) (d+2*j) (total j w) = directory m d (j+1) w := by
  unfold directory
  rw [← offsets_even w j,paint_succ,show 2*(j+1)=2*j+1+1 by omega,← paint_succ m _ d (2*j+1),offsets_odd]
  funext b
  by_cases hb : b=d+(2*j+1)
  · subst b; rw [put,ite_eq_left rfl,paint,ite_eq_right (by omega),hz]
  rw [put,ite_eq_right hb]

theorem growing_push (m : Tape) {h d n j : Nat} (hd : h<d) (hj : j<n)
    (w : Tape) (v : Nat → Mem) (hz : m (d+(2*j+1))=0) :
    put (growing m h d n w v j) (d+2*j) (total j w) =
      outcome (directory m d (j+1) w) h (d+2*n) (total j w) (Ladder.concat w v j) := by
  rw [←directory_push m d _ _ hz]
  funext b
  unfold growing outcome put paint
  by_cases hb : b=d+2*j
  · subst b
    simp only [ite_true,ite_eq_right (show d+2*j ≠ h by omega)]
    rw [ite_eq_right (by omega)]
  simp only [ite_eq_right hb]

theorem growing_end (m : Tape) {h d : Nat} (hd : h<d) (n : Nat) (w : Tape) (v : Nat → Mem) :
    put (growing m h d n w v n) h (storage n w) =
      outcome m h d (storage n w) (Ladder.assemble n w v) := by
  have he := outcome_join m hd n (total n w) (offsets w) (Ladder.concat w v n)
  rw [show outcome m h d (storage n w) (Ladder.assemble n w v) =
    put (outcome (outcome m h d n (offsets w)) h (d+2*n) (total n w) (Ladder.concat w v n))
      h (storage n w) from he.symm]
  funext b
  unfold growing outcome directory paint put
  by_cases hb : b=h
  · simp [hb]
  simp only [ite_eq_right hb]

end RangeMode.AG
