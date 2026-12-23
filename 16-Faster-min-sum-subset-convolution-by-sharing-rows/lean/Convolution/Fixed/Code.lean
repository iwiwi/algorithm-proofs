module

public import Convolution.Fixed.Overlap
public import Convolution.Select.Work

@[expose] public section
set_option autoImplicit false

/-! Greedy construction of a binary matrix. At each extension the new
addresses translate the old image, including multiplicities. The test
for a translation uses only counts of bits, without generating ticket lists. -/

namespace MSSC

/-- Give every Hamming layer equal total mass. The factor 2^m
clears the denominator in the mean. -/
def measure (m : Nat) (D : Mask) := 2^m * (fac (pop D)*fac (m-pop D))

def average (m : Nat) := (m+1)*fac m

theorem measure_sum (m : Nat) :
    mass (cube m) (measure m) = 2^m * average m := by
  have he (k) (hk : k ∈ List.range (m+1)) :
      mass (cube m) (fun D => if pop D=k then measure m D else 0) = 2^m*fac m := by
    rw [← binom_fac (Nat.le_of_lt_succ (List.mem_range.mp hk)),binom_sum,← mass_mul_right,
      ← mass_mul_left]
    apply mass_congr
    intro D _
    split
    · rename_i h; simp [measure,h]
    · simp
  have hs := mass_congr he
  rw [mass_const,List.length_range,mass_swap] at hs
  apply Eq.trans _ (hs.trans (by unfold average; ac_rfl))
  apply mass_congr
  intro D hD
  have hh : pop D ∈ List.range (m+1) := List.mem_range.mpr
    (Nat.lt_succ_of_le (Nat.le_trans (pop_le D) (Nat.le_of_eq (mem_cube.mp hD))))
  rw [mass_single List.nodup_range hh]
  · simp
  · intro k _ ne; simp [Ne.symm ne]

def extend (c : Code) (D : Mask) := c.zipWith (fun u x => x::u) D
def shiftCost (m t : Nat) (c : Code) (D : Mask) :=
  mass (cube t) (fun v => measure m (bxor (shift c v) D))
def column (m t : Nat) (c : Code) :=
  select (cube m) [] (shiftCost m t c)
def matrix (m : Nat) : Nat → Code
  | 0 => List.replicate m []
  | t+1 => extend (matrix m t) (column m t (matrix m t))

variable {m t : Nat} {c : Code} {D : Mask}

theorem column_length (m t : Nat) (c : Code) : (column m t c).length = m :=
  mem_cube.mp (select_spec (by rw [length_cube]; exact Nat.pow_pos (by decide)) _ _).1

theorem matrix_length (m t : Nat) : (matrix m t).length = m := by
  induction t with
  | zero => simp [matrix]
  | succ t ih => simp [matrix,extend,ih,column_length]

theorem matrix_bits (m t : Nat) : ∀ a ∈ matrix m t, a.length = t := by
  induction t with
  | zero =>
    intro a ha
    have he := List.eq_of_mem_replicate (by simpa [matrix] using ha : a ∈ List.replicate m [])
    simp [he]
  | succ t ih =>
    intro a ha
    rw [matrix,extend] at ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    rw [List.getElem_zipWith]
    rw [List.length_cons,ih _ (List.getElem_mem _)]

theorem extend_shift (h : c.length = D.length) (v : Mask) :
    shift (extend c D) (false::v) = shift c v ∧
    shift (extend c D) (true::v) = bxor (shift c v) D := by
  induction c generalizing D with
  | nil => simp [shift,extend,bxor]
  | cons a c ih =>
    cases D with
    | nil => simp at h
    | cons x D =>
      have he := ih (by simpa using h : c.length = D.length)
      simp only [extend,shift] at *
      simp [he.1,he.2,Bool.xor_comm]

theorem shift_cost_sum (hc : c.length = m) (t : Nat) :
    mass (cube m) (shiftCost m t c) = 2^m * (2^t * average m) := by
  have h (v : Mask) :
      mass (cube m) (fun D => measure m (bxor (shift c v) D)) = 2^m * average m := by
    have hv : shift c v ∈ cube m := mem_cube.mpr ((shift_length c v).trans hc)
    rw [← mass_map, mass_perm (bxor_perm hv),measure_sum]
  unfold shiftCost
  rw [mass_swap]
  simp only [h,mass_const,length_cube]
  ac_rfl

theorem column_cost (hc : c.length = m) (t : Nat) :
    shiftCost m t c (column m t c) ≤ 2^t * average m := by
  have h := select_mean (l := cube m) [] (shiftCost m t c)
  rw [length_cube,shift_cost_sum hc] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.pow_pos (by decide))

theorem mass_others (t : Nat) (f : Mask → Nat) :
    mass (cube t) f = f (zeros t) + mass (others t) f := by
  have e := total_others t (fun v => (f v : Int))
  rw [← mass_as_total,← mass_as_total] at e
  omega

theorem extend_measure (h : c.length = m) (hd : D.length = m) (t : Nat) :
    mass (others (t+1)) (fun v => measure m (shift (extend c D) v)) =
    mass (others t) (fun v => measure m (shift c v)) + shiftCost m t c D := by
  have he := extend_shift (h.trans hd.symm)
  have h₁ (v) := (he v).1
  have h₂ (v) := (he v).2
  have e := mass_others (t+1) (fun v => measure m (shift (extend c D) v))
  rw [cube_succ,mass_append,mass_map,mass_map,zeros_succ,h₁] at e
  simp only [h₁,h₂] at e
  rw [mass_others t (fun v => measure m (shift c v))] at e
  unfold shiftCost
  rw [Nat.add_assoc] at e
  exact (Nat.add_left_cancel e).symm

theorem matrix_bound (m t : Nat) :
    mass (others t) (fun v => measure m (shift (matrix m t) v)) ≤ 2^t * average m := by
  induction t with
  | zero => simp [others,cube,draws,zeros]
  | succ t ih =>
    rw [matrix,extend_measure (matrix_length ..) (column_length ..),Nat.pow_succ,Nat.mul_two,
      Nat.add_mul]
    exact Nat.add_le_add ih (column_cost (matrix_length ..) t)

def fixedSum (m t : Nat) (c : Code) :=
  mass (others t) (fun v => 3^(m-pop (shift c v)))
def rightSum (t : Nat) (c : Code) :=
  mass (others t) (fun v => rightMass (shift c v))
def volumeSum (f : Factors) (t : Nat) (c : Code) :=
  mass (others t) (fun v => f.volume (shift c v))

/-- A single code controls every product of per-coordinate weights. -/
theorem matrix_moment (m t a b : Nat) :
    2^m * mass (others t) (fun v => a^(m-pop (shift (matrix m t) v)) *
      b^pop (shift (matrix m t) v)) ≤ 2^t * ((m+1)*(a+b)^m) := by
  have hg := Nat.mul_le_mul_right ((a+b)^m) (matrix_bound m t)
  apply Nat.le_of_mul_le_mul_right _ (fac_pos m)
  apply Nat.le_trans _ (Nat.le_trans hg (Nat.le_of_eq (by unfold average; ac_rfl)))
  rw [← mass_mul_left,← mass_mul_right,← mass_mul_right]
  apply mass_le
  intro v _
  let D := shift (matrix m t) v
  have hp : pop D ≤ m := Nat.le_trans (pop_le D)
    (Nat.le_of_eq ((shift_length ..).trans (matrix_length ..)))
  rw [← binom_fac hp]
  apply Nat.le_trans _ (Nat.mul_le_mul_left (measure m D) (binom_term m a b (pop D)))
  exact Nat.le_of_eq (by unfold measure D; ac_rfl)

theorem matrix_fix (m t : Nat) :
    fixedSum m t (matrix m t) ≤ 2^t * ((m+1)*2^m) := by
  have h := matrix_moment m t 3 1
  simp only [Nat.one_pow,Nat.mul_one,show 3+1=2*2 by decide,Nat.mul_pow] at h
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^m from Nat.pow_pos (by decide))
  exact Nat.le_trans h (Nat.le_of_eq (by ac_rfl))

theorem matrix_right (m t : Nat) :
    2^m * rightSum t (matrix m t) ≤ 2^t * ((m+1)*5^m) := by
  simp only [rightSum,rightMass,shift_length,matrix_length]
  exact matrix_moment m t 2 3

theorem matrix_volume (f : Factors) (m t : Nat) :
    2^m * volumeSum f t (matrix m t) ≤ 2^t * ((m+1)*f.gross^m) := by
  simp only [volumeSum,Factors.volume,shift_length,matrix_length]
  exact matrix_moment m t f.off f.on

theorem matrix_leaders (m p t : Nat) :
    2^t * (selected m p t (matrix m t)).length ≤
      (useful m p).length + 2^t * ((m+1)*2^m) := by
  rw [selected_count (matrix_length ..),mass_others]
  apply Nat.add_le_add
  · apply Nat.le_trans (mass_bound (b := 1) ?_) (by simp)
    intro r _
    unfold hit; split <;> decide
  · apply Nat.le_trans _ (matrix_fix m t)
    apply mass_le
    intro v _
    exact useful_fixed ((shift_length (matrix m t) v).trans (matrix_length ..)) p

end MSSC
