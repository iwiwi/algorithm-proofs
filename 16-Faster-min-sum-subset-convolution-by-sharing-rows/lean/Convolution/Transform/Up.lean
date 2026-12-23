module

public import Convolution.Transform.Down

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! Collect child results, apply the last transform and decode all
positions. The direct leaf rule is also charged explicitly. -/

namespace MSSC.Shifts.Plan

def childrenOut (a : Plan) := (List.range (height a.p)).map a.value

def gathered (a : Plan) := array (height a.p) a.w a.value

def inverse : Work cap (fun a => (a.data,a.childrenOut)) result size := by
  have j := H.attach childrenOut
  have u := W.attach childrenOut
  have g := gather (f := value) j u (fun _ => Nat.pow_pos (by decide)) pos
    (Fast.id _).snd (F.attach childrenOut) values
  apply g.save
  exact transform_work ((D.attach childrenOut).fast.attach gathered) dp (u.attach gathered)
    ((S.attach childrenOut).attach gathered) (Fast.id _).snd short_rows pos eq

def reconstruct : Work cap (fun a => (a.data,a.childrenOut)) answer size := by
  have st : ShortTable cap result := short_transform dp w _ short_rows
  apply inverse.save
  have d := decode_work ((H.attach childrenOut).attach result)
    ((L.attach childrenOut).attach result) (Fast.id _).snd st
    (fun _ => Nat.pow_pos (by decide)) (fun _ => Nat.pow_pos (by decide))
  exact (d.change correct).weaken fun a =>
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))

def up : Work cap (fun a => (a.data,a.calls.map answer)) answer bill := by
  apply (test.attach _).branch
  · have e (p : When split true) : p.val.calls.map answer = p.val.childrenOut :=
      delivered _ (of_decide_eq_true p.property)
    have hv := (Fast.id (n := fun p : When split true => p.val.cap)
      (fun p => (p.val.data,p.val.calls.map answer))).change
      (y' := fun p => (p.val.data,p.val.childrenOut))
      (fun p => congrArg (Prod.mk p.val.data) (e p))
    exact hv.before ((reconstruct.budget area_bound).pull Subtype.val)
  · have d := direct (Known.power2 P.fast poly) F G sf sg (fun _ => Nat.pow_pos (by decide))
    apply (Fast.id _).fst.before
    apply (d.pull Subtype.val).budget
    apply ((Within.refl _ _).times (2^6)).mono
    intro a
    have lt : a.val.p < 6 := Nat.lt_of_not_ge (of_decide_eq_false a.property)
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt lt)) (units_le _)

def cost : Work cap data answer bill :=
  Work.tree calls poly (fun a => Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) (units_le a.p))
    down up (fun a _ h => a.step h) children

end MSSC.Shifts.Plan
