module

public import RangeMode.AgDescribed

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Probe

set_option exponentiation.threshold 1024

theorem work_stage (a : Band.Params) : stageWork a 64=a.W*a.d := by
  rw [stageWork,←a.M_eq, Band.Params.W, Band.Params.d]
  calc
    _=a.G*a.M*a.Q*a.B := by ac_rfl
    _=a.Q*(a.V*a.t*(a.w*a.t^2))*a.B := by rw [a.eqQ,a.GQ]
    _=_ := by ac_rfl

theorem product_rate (a : Band.Params) :
    Dense.classes a.core*(a.groups*productWork a)≤surveyWork a := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=2) a.zp)
  rw [surveyWork,stage_shift,work_stage,←Nat.mul_assoc (Dense.classes _)]
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ a.copies))
  unfold productWork
  apply Nat.le_trans _ (Nat.mul_le_mul_right a.d
    (Nat.div_mul_le_self a.W (a.Z^512)))
  calc
    _=thinWork a*(a.Z^322*a.Z^2)*a.d := by ac_rfl
    _≤_ := by rw [←Nat.pow_add]
              exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (a.power (by decide)))

variable {I : Type} {e : Env I} {a : I → Band.Params} {A : I → List Nat}

theorem Described.products (h : Described e a A) :
    Writes e (fun i => Dense.area (a i).core)
      (fun i => Dense.products (a i).core ((a i).common.P (A i)))
      (fun i => surveyWork (a i)) (fun i => 12*(a i).W) := by
  apply Writes.mono _ (fun i => product_rate (a i))
  apply Writes.times (w:=fun i c => pack (a i).H.body (fun d =>
    (a i).H.build (denseLeft (a i) (A i) c) (denseRight (a i) (A i) c d)))
    (t:=fun i => (a i).groups*productWork (a i)) h.classes
    (fun i => Nat.mul_pos (Dense.gp (a i).core) (product_positive _))
  intro J g f c hf hc hi
  apply Writes.times (t:=fun i => productWork (a (f i)))
    (h.groups.pull hf) (fun _ => product_positive _)
  intro K l m d hm hd _
  have u := h.pull (hf.trans hm)
  exact u.productBuild (u.leftMatrix (hc.pull hm))
    (u.rightMatrix (hc.pull hm) (fun _ => hi _) hd)
    (fun _ _ _ => bit_le _) (fun _ _ _ => bit_le _)

end RangeMode.AG
