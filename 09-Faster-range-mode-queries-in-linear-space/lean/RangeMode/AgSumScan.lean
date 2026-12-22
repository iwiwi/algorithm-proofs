module

public import RangeMode.AgTableScan

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe

theorem total_mono_right (f : Tape) {n m : Nat} (h : n≤m) :
    total n f≤total m f := by
  rw [show m=n+(m-n) by omega,Mix.total_plus]
  omega

def segmentTotal (v : Tape) (j k : Nat) := total k v - total (k-2^j) v

theorem segment_step (v : Tape) (j k : Nat) :
    segmentTotal v (j+1) k=segmentTotal v j k + segmentTotal v j (k-2^j) := by
  unfold segmentTotal
  rw [Nat.pow_succ,Nat.mul_two,←Nat.sub_sub]
  have ha := total_mono_right v (Nat.sub_le k (2^j))
  have hb := total_mono_right v (Nat.sub_le (k-2^j) (2^j))
  omega

theorem segment_last (v : Tape) {j k : Nat} (hk : k≤2^j) : segmentTotal v j k=total k v := by
  rw [segmentTotal,Nat.sub_eq_zero_of_le hk,total,Nat.sub_zero]

theorem segment_first (v : Tape) (k : Nat) : segmentTotal v 0 (k+1)=v k := by
  simp [segmentTotal,total]

variable {I : Type} {e : Env I} {m d t : I → Nat} {v : I → Tape}

theorem Writes.sums (hm : Know e m) (hd : Know e d) (he : Room e)
    (hv : Access e m v t) (limit : ∀ i, m i≤2^d i)
    (hw : Word e (fun i => m i+1)) (hp : Word e (fun i => 2^d i))
    (hs : Word e (fun i => total (m i) (v i))) :
    Writes e (fun i => m i+1) (fun i j => (total j (v i) : Int))
      (fun i => rounds (m i+1) (d i) (t i)) (fun i => 2*(m i+1)+1) := by
  apply (Writes.scan (v:=fun i => segmentTotal (v i)) (t:=t)
    (hm.add he.one hw) hd _ _).congr
  · intro i j hj
    exact congrArg (fun x : Nat => (x : Int)) (segment_last _ (Nat.le_trans
      (Nat.le_of_lt_succ hj) (limit i)))
  · constructor
    intro J g f k hf hk hi
    apply Eval.casesLE (he.one.pull hf) hk
    · apply (hv.get (hf.trans (g.on_refines _)) ((hk.sub (he.one.pull hf)).cut _)
        (fun i => by have := hi i.val; have := i.property; omega)).congr
      intro i
      exact (segment_first _ _).symm.trans (congrArg _ (Nat.sub_add_cancel i.property))
    apply ((Know.zero _).eval _).congr
    intro i
    rw [show k i.val=0 from by have := i.property; omega]
    simp [segmentTotal,total]
  intro J g f j k hf hj hi hc hk hl
  have hu := hk.sub (hj.pow ((hp.pull hf).le
    (fun i => Nat.pow_le_pow_right (by decide) (Nat.le_of_lt (hi i)))))
  have hl' i := Nat.lt_of_le_of_lt (Nat.sub_le _ (2^j i)) (hl i)
  apply ((hc.at hk hl).add (hc.at hu hl') ((hs.pull hf).le ?_)).congr
  · intro i; exact (segment_step ..).symm
  intro i
  rw [← segment_step]
  exact Nat.le_trans (Nat.sub_le _ _) (total_mono_right _ (Nat.le_of_lt_succ (hl i)))

end RangeMode.AG
