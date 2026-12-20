module

public import Interval.RelocateTicks

@[expose] public section

namespace Interval.Direct.Meter
open OrderedKeys (Tree)
variable {τ : Domain}

def push (w : Params) (t : Tree τ) (r : Nat) (xs : Pool τ.T) (s : Frames τ) :
    Costed (Update τ) :=
  let v := build w none t xs (current s)
  ⟨⟨⟨r,v.value.patch⟩ :: s,1+v.value.work⟩,1+v.ticks⟩

def carry (w : Params) (t : Tree τ) (r : Nat)
    (xs : Pool τ.T) : Frames τ → Costed (Update τ)
  | [] => push w t r xs []
  | b :: bs =>
    if b.rank = r then
      let u := carry w t (r+1) (xs ++ b.items) bs
      let list := b.patch.bag.cost
      ⟨⟨u.value.frames,1+xs.length+list+u.value.work⟩,1+2*xs.length+2*list+u.ticks⟩
    else push w t r xs (b :: bs)

variable {X : Times τ} {w : Params} {t : Tree τ} {r c age : Nat}
  {s : Frames τ} {xs p : Pool τ.T}

theorem push_ok (r : Nat) (world : World w X)
    (ch : Chain X t age s p c) (fit : Fits X t (xs ++ p)) :
    let b := Direct.push w t r xs s
    Accounts w b b.work (push w t r xs s) := by
  let q := arrange (xs++p)
  have perm := arrange_perm (xs++p)
  have reg := (fit.perm perm.symm).region ch.zone.axis (arrange_order fit.keys)
  obtain ⟨f, localPerm, orig⟩ := split_color fit.keys perm X
  have same : older X f q = p := (reg.older f).order.unique ch.zone.order orig
  have prev : Chain X t age s (older X f q) c := by rw [same]; exact ch
  obtain ⟨eq,pay⟩ := build_ok world reg prev.index localPerm.symm
  simp only [Accounts,push,Direct.push,eq,true_and,Nat.mul_add,Nat.mul_one]
  exact Nat.add_le_add (tariff_pos w) pay

theorem carry_ok (r : Nat) (world : World w X)
    (ch : Chain X t age s p c) (fit : Fits X t (xs ++ p)) :
    let b := Direct.carry w t r xs s
    Accounts w b b.work (carry w t r xs s) := by
  induction s generalizing p xs r c age with
  | nil =>
    dsimp only
    rw [carry,Direct.carry]
    exact push_ok r world ch fit
  | cons b bs ih =>
    dsimp only
    rw [carry,Direct.carry]
    split
    next =>
      obtain ⟨reg,f,A,cl,cb,base,layer,_,_⟩ := ch
      have items : b.items = localJobs X f p :=
        layer.here.payload.items (ord_jobs reg.order X f)
      have step : (b.items ++ older X f p).Perm p :=
        by rw [items]; exact split_perm X f p
      have pm : ((xs ++ b.items) ++ older X f p).Perm (xs ++ p) := by
        rw [List.append_assoc]
        exact step.append_left _
      obtain ⟨eq,pay⟩ := ih (r+1) base (fit.perm pm.symm)
      simp only [Accounts,eq,true_and,Nat.mul_add,Nat.mul_one]
      exact Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add (tariff_pos w) (pair_le w _)) (pair_le w _)) pay
    next => exact push_ok r world ch fit

end Interval.Direct.Meter
