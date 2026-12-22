module

public import Interval.StageTicks

@[expose] public section

namespace Interval.Direct.Meter
open OrderedKeys (Tree Token finish)
variable {τ : Domain}

/-- Split lengths in List.mergeSort. Four linear scans cover splitting,
merging, and the linear bookkeeping at that level. -/
def sortTicks (m : Nat) : Nat :=
  if m < 2 then 1
  else 1+4*m+sortTicks ((m+1)/2)+sortTicks (m/2)
termination_by m
decreasing_by all_goals omega

theorem sort_le {d m : Nat} (room : m ≤ 2^d) : sortTicks m ≤ 1+5*d*m := by
  induction d generalizing m with
  | zero => rw [sortTicks,ite_eq_left (by rw [Nat.pow_zero] at room; omega)]; omega
  | succ d ih =>
    rw [sortTicks]
    split
    · omega
    rw [Nat.pow_succ] at room
    have a := ih (m := (m+1)/2) (by omega)
    have b := ih (m := m/2) (by omega)
    have order : (m+1)/2+m/2 = m := by omega
    have sum := congrArg (fun n => 5*d*n) order
    simp only [Nat.mul_add] at sum
    rw [Nat.mul_succ,Nat.add_mul]
    omega

def setup (w : Params) (m : Nat) (ys : List (Token τ)) :=
  4+sortTicks m+5*m+Tree.medianTicks m ys+line w*m

def beginEpoch (w : Params) (xs : Pool τ.T) : Costed (Transaction τ) :=
  let m := xs.length
  let ys := (arrange xs).map finish
  let t := Tree.median m ys
  let v := push w t (w.w+1) xs []
  ⟨⟨⟨t,v.value.frames,dictionary w xs⟩,2+m+v.value.work⟩,setup w m ys+v.ticks⟩

def reset (w : Params) (s : Core τ) : Costed (Transaction τ) :=
  let u := beginEpoch w (members s.frames)
  let a := listing s.frames
  ⟨⟨u.value.core,a+u.value.work⟩,2*a+u.ticks⟩

variable {w : Params} {X : Times τ} {xs : Pool τ.T}
  {age c : Nat} {s : Core τ}

theorem setup_le {m : Nat} {ys : List (Token τ)}
    (size : ys.length = m) (len : m ≤ w.n) (short : (Tree.median m ys).height ≤ height w.w) :
    setup w m ys + 16*line w ≤ tariff w * (2+m) := by
  have sort := sort_le (Nat.le_trans len w.fits)
  have med := Tree.median_le (Nat.le_of_eq size) short
  rw [size] at med
  have constant : 4+1+1+16*line w ≤ tariff w * 2 := by unfold tariff line; omega
  have enough : 5*w.w+5+6*height w.w+line w ≤ tariff w := by
    unfold height tariff line; omega
  have variableCost := Nat.mul_le_mul_right m enough
  simp only [Nat.add_mul] at variableCost
  rw [setup,Nat.mul_add (tariff w)]
  omega

theorem begin_ok (world : World w X) (known : Seen X xs) (live : Valid w.n xs) :
    Paid w (Direct.beginEpoch w xs) (beginEpoch w xs) := by
  obtain ⟨bal,size,_,axis,fit⟩ := initial_ok known live
  have len := live.2.1
  have short := short_tree w bal (by omega)
  have nil : Chain X (initial xs) (2^(w.w+1)) [] [] 0 :=
    ⟨⟨axis,by simp [Seen],.nil,by simp⟩,rfl,rfl⟩
  obtain ⟨eq,pay⟩ := push_ok (w.w+1) world nil fit
  have charge := setup_le (ys := (arrange xs).map finish)
    (by rw [List.length_map,(arrange_perm _).length_eq]) len short
  simp only [initial] at eq pay
  simp only [Paid,beginEpoch,Direct.beginEpoch,initial,eq,true_and]
  rw [Nat.mul_add (tariff w),Nat.mul_add (tariff w)]
  rw [Nat.mul_add (tariff w)] at charge
  omega

theorem reset_ok (active : Active w X age s xs c) :
    Paid w (Direct.reset w s) (reset w s) := by
  have pm := active.contents
  have v := active.valid
  have valid : Valid w.n (members s.frames) :=
    ⟨(pm.symm.map _).nodup v.1, by rw [pm.length_eq]; exact v.2.1,
      fun _ m => v.2.2 _ (pm.subset m)⟩
  obtain ⟨_,world,seen,_⟩ := epoch_world valid []
  obtain ⟨eq,pay⟩ := begin_ok world seen valid
  simp only [Paid,reset,Direct.reset,eq,true_and]
  rw [Nat.mul_add,Nat.add_assoc]
  exact Nat.add_le_add (pair_le w _) pay

end Interval.Direct.Meter
