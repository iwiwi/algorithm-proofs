module

public import Convolution.Wide.Program

@[expose] public section
set_option autoImplicit false

/-!
Break a long-precision enumeration into groups indexed by the first
floor(n/10) bits of the output. A common allowance suffices even for
the group with all these bits set. Each group returns only its minima.
-/

namespace MSSC.Wide

def batchBits (n : Nat) := n/10
def tailBits (n : Nat) := n-batchBits n

theorem parts (n : Nat) : batchBits n + tailBits n = n := by
  unfold tailBits batchBits; omega

theorem groups (n : Nat) : 2^batchBits n ≤ pace n := by
  apply (Nat.le_div_iff_mul_le (peak_positive n)).mpr
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr
  rw [Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))
  let j := batchBits n
  have e : n = 10*j+n%10 := by unfold j batchBits; omega
  have h := Nat.mul_le_mul (Nat.pow_le_pow_left
    (show 2*257998897^10 ≤ 280873497^10 by decide) j)
    (Nat.pow_le_pow_left (show 257998897 ≤ 280873497 by decide) (n%10))
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,Nat.mul_assoc,← Nat.pow_add,← Nat.pow_add,
    ← e] at h
  exact h

theorem expensive {n b : Nat} (h : narrow n b = false) :
    2^batchBits n * 3^tailBits n ≤ 3^30 * ((b+1)*peakRate n) := by
  by_cases e : n ≤ 16
  · apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _))
    rw [← Nat.pow_add,parts]
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (show n ≤ 30 by omega))
      (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) (peak_positive _)))
  have hb : 2^(n/6) ≤ b := by
    simp [narrow,show 16 < n by omega] at h
    omega
  let j := n/30
  have step : 2^3 * 3^27 * 100000000^30 ≤ 2^5 * 257998897^30 := by decide
  have e' : n = 30*j+n%30 := by unfold j; omega
  have eq : 2^batchBits n * 3^tailBits n ≤
      3^30 * (2^3 * 3^27)^j := by
    have d : batchBits n ≤ 3+3*j := by unfold j batchBits; omega
    have l : tailBits n ≤ 27+27*j := by unfold j tailBits batchBits; omega
    apply Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) d)
      (Nat.pow_le_pow_right (by decide) l))
    rw [Nat.pow_add,Nat.pow_add,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,
      Nat.mul_mul_mul_comm (2^3)]
    exact Nat.mul_le_mul_right _ (by decide)
  have u : (2^3 * 3^27)^j * 100000000^n ≤ 2^(n/6) * 257998897^n := by
    have v := Nat.mul_le_mul (Nat.pow_le_pow_left step j)
      (Nat.pow_le_pow_left (show 100000000 ≤ 257998897 by decide) (n%30))
    rw [Nat.mul_pow (2^3*3^27),Nat.mul_pow (2^5),← Nat.pow_mul,← Nat.pow_mul,
      ← Nat.pow_mul,Nat.mul_assoc,Nat.mul_assoc (2^(5*j)),← Nat.pow_add,← Nat.pow_add,
      ← e'] at v
    exact Nat.le_trans v (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
      (show 5*j ≤ n/6 by unfold j; omega)))
  have v : 257998897^n < (peakRate n+1)*100000000^n := by
    unfold peakRate
    exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mp (Nat.lt_succ_self _)
  have w := Nat.le_trans u (Nat.mul_le_mul_left _ (Nat.le_of_lt v))
  rw [← Nat.mul_assoc] at w
  apply Nat.le_trans eq
  apply Nat.mul_le_mul_left
  apply Nat.le_trans (Nat.le_of_mul_le_mul_right w (Nat.pow_pos (by decide)))
  have hv : 2^(n/6) ≤ peakRate n :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) (cube_peak _)
  rw [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ hb) hv

theorem rows (d e : Nat) : cube (d+e) =
    (cube d).flatMap (fun u => (cube e).map (fun v => u++v)) := by
  induction d with
  | zero => simp [show cube 0 = [[]] from rfl]
  | succ d ih =>
    rw [Nat.succ_add,cube_succ,ih,cube_succ]
    simp [List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def]

def block (x : Input) (u : Mask) :=
  (cube (tailBits x.n)).map fun v => x.solve (u++v)

theorem blocks (x : Input) :
    ((cube (batchBits x.n)).map (block x)).flatten = encode x.n x.solve := by
  change _ = (cube x.n).map x.solve
  have h := rows (batchBits x.n) (tailBits x.n)
  rw [parts] at h
  rw [h,List.map_flatMap]
  simp only [List.map_map,Function.comp_def,List.flatMap_def]
  rfl

end MSSC.Wide
