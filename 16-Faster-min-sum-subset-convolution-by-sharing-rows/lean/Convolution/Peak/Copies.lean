module

public import Convolution.Peak.Budget

@[expose] public section
set_option autoImplicit false

/-! Number and output size of serial chart calls. -/

namespace MSSC

namespace Profile
open Peak
variable (t : Profile)

theorem copy_bound :
    t.masks.length * 200000000^t.n ≤ t.tax * 210000000^t.n := by
  have hc : Charge t (2^t.n) 1 copyPrice := by
    simp [Charge,copyPrice,Six.block_cost,← Nat.pow_add,t.dim]
  have h := ((t.draw 65 35).mul hc).certified (copies_strict t.band)
  rw [Nat.mul_one,Nat.mul_assoc,← Nat.mul_pow] at h
  have b : t.masks.length*t.freq ≤ Block.slack t.n 2*t.count :=
    t.frame.bound 2 t.freq_pos
  apply Nat.le_of_mul_le_mul_right _ t.freq_pos
  rw [Nat.mul_right_comm]
  apply Nat.le_trans (Nat.mul_le_mul_right _ b)
  rw [Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left _ h)
  apply Nat.le_trans (m := Block.slack t.n 2*(4096*t.cushion)*210000000^t.n*t.freq)
    (Nat.le_of_eq (by ac_rfl))
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ (by decide : 4096 ≤ 8192))))

theorem copy_space : t.masks.length * 2^t.n ≤ t.tax * (peakRate t.n+1) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 100000000^t.n from Nat.pow_pos (by decide))
  rw [Nat.mul_assoc, ← Nat.mul_pow,Nat.mul_assoc, Nat.mul_comm (peakRate t.n+1)]
  apply Nat.le_trans t.copy_bound
  exact Nat.mul_le_mul_left _ (Nat.le_trans (Nat.pow_le_pow_left (by decide : 210000000 ≤ 257998897) _)
    (Nat.le_of_lt (cover_lower _ (Nat.pow_pos (by decide)))))

theorem copy_work : t.masks.length * peakRate t.n ≤ t.tax * (rate t.n+1) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 100000000^t.n from Nat.pow_pos (by decide))
  rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_comm (rate t.n+1)]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..))
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ (Nat.le_of_lt (cover_lower _ (Nat.pow_pos (by decide)))))
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 200000000^t.n from Nat.pow_pos (by decide))
  rw [Nat.mul_right_comm]
  apply Nat.le_trans (Nat.mul_le_mul_right _ t.copy_bound)
  rw [Nat.mul_assoc,Nat.mul_assoc,← Nat.mul_pow,← Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)

theorem copied_work :
    t.masks.length * ((t.spec.boost+1)*(peakRate t.n+1)) ≤
      (4*t.tax) * (rate t.n+1) := by
  have h : t.spec.boost * peakRate t.n ≤ chartRate t := Nat.div_mul_le_self ..
  have g := Nat.le_trans (Nat.le_mul_of_pos_right _ (peak_positive t.n)) h
  have a := Nat.mul_le_mul_left t.masks.length h
  have b := Nat.mul_le_mul_left t.masks.length g
  have c := Nat.le_trans (Nat.le_mul_of_pos_right t.masks.length (peak_positive _)) t.copy_work
  have := t.masks_bound
  have := t.copy_work
  rw [Nat.mul_assoc 4,Nat.add_mul,Nat.one_mul,Nat.mul_add t.spec.boost,Nat.mul_one,
    Nat.mul_add t.masks.length,Nat.mul_add t.masks.length,Nat.mul_add t.masks.length, Nat.mul_one]
  omega

end Profile

namespace Planned
variable {I A : Type} [Model A] {n : I → Nat} {x : I → A} {t : I → Profile}

theorem peakBound (_h : Planned n x t) :
    Within n (fun i => (t i).spec.endRoom) (fun i => peakRate (t i).n) :=
  .ofFactor (Poly.const 20481) fun _ => Profile.chart_peak _

theorem copySpace (h : Planned n x t) :
    Within n (fun i => (t i).masks.length * 2^(t i).n) (fun i => peakRate (t i).n) :=
  .ofFactor h.tax fun _ => Profile.copy_space _

theorem copyWork (h : Planned n x t) :
    Within n (fun i => (t i).masks.length * (((t i).spec.boost+1)*(peakRate (t i).n+1)))
      (fun i => (pace (t i).n+1)*peakRate (t i).n) :=
  .ofFactor ((Poly.const 4).mul h.tax) fun i => Nat.le_trans ((t i).copied_work)
    (Nat.mul_le_mul_left _ (Nat.le_trans (pace_lower _) (Nat.le_succ _)))

def masksPeak (h : Planned n x t) :
    Batch n x (fun i => (t i).masks) (fun i => peakRate (t i).n) :=
  (h.frame.quarters (b := fun i => (t i).n) (fun i => (t i).freq_pos)
    (fun _ => Nat.le_refl _)).grow (.by_le fun _ => cube_peak _)

end Planned
end MSSC
