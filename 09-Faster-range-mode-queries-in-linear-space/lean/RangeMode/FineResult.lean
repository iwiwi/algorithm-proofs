module

public import RangeMode.FineScale

@[expose] public section

namespace RangeMode.Fine
open RAM Machine Machine.Cmd Fringe Concrete

open Cross.Wide (factorW cutoffW)
def buildCmd (c : Bulk.Core) := prepareCmd (factorW c 1)
def queryC (c : Bulk.Core) := askRate^2*Band.coeff c 1

/-- The low branch as a finite program. Saturation invokes an exact
linear scan. The conditional time bound uses the true inner peak. -/
theorem program (c : Bulk.Core) (A : List Nat) (hn : 0<A.length)
    (hc : cutoffW c 1≤A.length.log2+1)
    (keys : ∀ x ∈ A, x<2^width A.length) :
    let n := A.length
    let L := n.log2+1
    let a := (plan c L hc).val
    ∃ t pre, Finishes (buildCmd c).program (width n) (startPre A) t pre ∧
      Within (cap n) (buildCmd c).program (width n) (startPre A) t ∧
      t*a.B≤2*prepRate (factorW c 1)*n^2 ∧ pre.reg 0=12*n ∧
      ∀ l z, l<z → z≤n →
        ∃ k out, Finishes queryCmd.program (width n) (startQuery pre n l z) k out ∧
          Within (cap n) queryCmd.program (width n) (startQuery pre n l z) k ∧
          Exact A l z (out.reg 0) ∧ out.mem=retained pre (12*n) ∧
          k≤askRate*(a.B+(z-l)) ∧
          (inner A a.B l z<2*a.B → k^2*L^4≤queryC c*n*(L.log2+1)) := by
  intro n L a
  have h : Linked c n a := link hn hc
  obtain ⟨t,pre,ht,hw,hp,hs,hm,hv⟩ := prepare h.clock h.rank keys
  refine ⟨t,pre,ht,hw,?_,hs,?_⟩
  · apply Nat.le_trans (Nat.mul_le_mul_right a.B hp)
    rw [Nat.mul_assoc,Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left n h.clock.high))
    rw [Nat.pow_two]; exact Nat.le_of_eq (by ac_rfl)
  intro l z hl hz
  obtain ⟨k,out,hk,ho,ha,he,hb⟩ := query h.clock.toShape hv hs hm hl hz
  refine ⟨k,out,hk,ho,he,by rw [hb,hs],Nat.le_trans ha (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (by split <;> omega) _)),?_⟩
  intro hh
  rw [ite_eq_right (Nat.not_le.mpr hh),Nat.add_zero] at ha
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ha 2))
  rw [Nat.mul_pow,Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left _ h.pace)
  unfold queryC; exact Nat.le_of_eq (by ac_rfl)

end RangeMode.Fine
