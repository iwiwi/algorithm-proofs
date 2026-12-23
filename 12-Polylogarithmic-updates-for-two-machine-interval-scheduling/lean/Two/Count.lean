module

public import Two.Action

@[expose] public section

namespace Two

variable {P : Int} {p q : Int} {j : Job}

theorem turn_late (ha : j.l < p) (hb : p < P) : turn P j.l p = p-P := by
  rw [turn_same _ (Int.sub_emod_right p P).symm, turn_eq (by omega) (by omega)]

theorem move_free (hj : (j.r : Int) < P) (ha : 0 ≤ p) (hb : p ≤ j.l)
    (v : j.l < j.r) : j.single P p = j.r-P := by
  unfold Job.single gate off
  rw [turn_eq (by omega) hb]
  omega

theorem move_late (hj : (j.r : Int) < P) (ha : j.l < p) (hb : p ≤ j.r) :
    j.single P p = p := by
  apply gate_idle
  rw [turn_late ha (by omega)]
  omega

theorem spare_free (hj : (j.r : Int) < P) (hp : 0 ≤ p) (fp : p ≤ j.l)
    (hq : 0 ≤ q) (fq : q ≤ j.l) (v : j.l < j.r) :
    j.second P p q = min q p := by
  unfold Job.second spare gate off
  rw [turn_eq (by omega) fp, turn_eq (by omega) fq]
  omega

theorem spare_busy (hj : (j.r : Int) < P) (p : Int) (nq : j.l < q) (bq : q ≤ j.r) :
    j.second P p q = q := by
  unfold Job.second spare
  apply gate_idle
  rw [turn_late nq (by omega)]
  omega

theorem spare_take (hj : (j.r : Int) < P) (np : j.l < p) (bp : p ≤ j.r) (q : Int) :
    j.second P p q = j.single P q := by
  unfold Job.second spare Job.single
  rw [turn_late np (by omega), Int.max_eq_left (by omega)]

/-- Forget the labels of the machines. The two offsets together encode the count. -/
structure Matches (P : Int) (p q : Int) (s : Front) : Prop where
  lo : min (p%P) (q%P) = s.x
  hi : max (p%P) (q%P) = s.y
  total : p + q + s.n * P = (s.x : Int) + s.y

theorem unfold_input {f : Int → Int} (h : Lift P f) (x : Int) :
    f x = f (x%P) + (x-x%P) := h.same (Int.emod_emod ..).symm

theorem intOrder (a b : Int) : a ≤ b ∨ b < a := by omega

theorem matches_step {s : Front} (v : j.l < j.r) (hr : (j.r : Int) < P)
    (rd : Ready s j.r) (m : Matches P p q s) :
    Matches P (j.single P p) (j.second P p q) (step j s) := by
  rw [unfold_input (single_lift (by omega) v) p,
    unfold_input (f:=j.second P p) (lift_spare (by omega) p) q,
    show j.second P p = j.second P (p%P) by exact spare_same _ _ (Int.emod_emod ..).symm]
  have lo := m.lo
  have hi := m.hi
  have tot := m.total
  have hp := Int.emod_nonneg p (by omega : P ≠ 0)
  have hq := Int.emod_nonneg q (by omega : P ≠ 0)
  have bp : p%P ≤ j.r := by have := rd.2; omega
  have bq : q%P ≤ j.r := by have := rd.2; omega
  have cp : P ∣ p-p%P := div_diff.mpr (Int.emod_emod ..).symm
  have cq : P ∣ q-q%P := div_diff.mpr (Int.emod_emod ..).symm
  have r := Int.emod_eq_of_lt (a:=(j.r : Int)) (by omega) hr
  have mm := Int.emod_eq_of_lt (a:=min (q%P) (p%P)) (b:=P) (by omega) (by omega)
  rcases intOrder (p%P) (j.l : Int) with fp|np
  · rw [move_free hr hp fp v]
    rcases intOrder (q%P) (j.l : Int) with fq|nq
    · rw [spare_free hr hp fp hq fq v, step, ite_eq_left (by omega)]
      constructor <;>
        simp only [shift_mod _ cp,shift_mod _ cq,Int.sub_emod_right,r,mm,
          Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul] <;> omega
    · rw [spare_busy hr _ nq bq,step,ite_eq_right (by omega),ite_eq_left (by omega)]
      constructor <;>
        simp only [shift_mod _ cp,shift_mod _ cq,Int.sub_emod_right,r,Int.emod_emod,
          Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul] <;> omega
  · rw [move_late hr np bp,spare_take hr np bp]
    rcases intOrder (q%P) (j.l : Int) with fq|nq
    · rw [move_free hr hq fq v,step,ite_eq_right (by omega),ite_eq_left (by omega)]
      constructor <;>
        simp only [shift_mod _ cp,shift_mod _ cq,Int.sub_emod_right,r,Int.emod_emod,
          Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul] <;> omega
    · rw [move_late hr nq bq,step,ite_eq_right (by omega),ite_eq_right (by omega)]
      constructor
      · simp only [shift_mod _ cp,shift_mod _ cq,Int.emod_emod]; omega
      · simp only [shift_mod _ cp,shift_mod _ cq,Int.emod_emod]; omega
      · omega

def Fits (P : Int) (s : List Job) := ∀ i ∈ s, (i.r : Int) < P

theorem matches_scan {s : List Job} (ho : Ordered s) (v : Valid s) (hf : Fits P s) :
    Matches P (first P s 0) (diag P s 0) (scan s) := by
  induction s with
  | nil => constructor <;> simp [first, diag, second, scan]
  | cons j s ih =>
    have o := List.pairwise_cons.mp ho
    have w := valid_cons v
    exact matches_step w.1 (hf j (by simp)) (scan_ready o.2 o.1)
      (ih o.2 w.2 (fun i hi => hf i (by simp [hi])))

def answer (P p q : Int) : Nat := (-(p/P + q/P)).toNat

theorem matches_count {s : Front} (h : 0 < P) (m : Matches P p q s) :
    answer P p q = s.n := by
  have e : P * (-(p/P + q/P)) = P * s.n := by
    rw [Int.mul_neg,Int.mul_add,Int.mul_comm P (s.n:Int)]
    have := m.lo
    have := m.hi
    have := m.total
    have := Int.emod_add_mul_ediv p P
    have := Int.emod_add_mul_ediv q P
    omega
  have := Int.eq_of_mul_eq_mul_left (show P ≠ 0 by omega) e
  unfold answer
  omega

theorem action_maximum {s : List Job} (h : 0 < P) (ho : Ordered s)
    (v : Valid s) (hf : Fits P s) :
    Maximum s (answer P (first P s 0) (diag P s 0)) := by
  rw [matches_count h (matches_scan ho v hf)]
  exact greedy_maximum ho v

end Two
