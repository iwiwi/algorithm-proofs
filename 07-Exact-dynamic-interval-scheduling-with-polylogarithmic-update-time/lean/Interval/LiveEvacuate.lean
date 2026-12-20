module

public import Interval.LiveQuota

@[expose] public section

namespace Interval.Live
open Direct
open OrderedKeys (Tree)
variable {τ : Domain}


def evacuate (t : Tree τ) : Frames τ → Update τ
  | [] => ⟨[],1,1,0⟩
  | b::bs =>
    let base := evacuate t bs
    let v := sweep t b.patch (current base.frames)
    let n := 1+v.cost+base.heap
    ⟨⟨b.rank,v.patch⟩::base.frames,n,n,0⟩

variable {X : Times τ} {w : Params} {t : Tree τ} {s : Frames τ}
  {p : Pool τ.T} {a r c : Nat}

theorem evacuate_ok (ch : Chain X t a s p c) (lay : Layout w.w r s)
    (age : a ≤ 2^r) (bal : t.balanced) (size : t.size ≤ 2*w.n) :
    let z := evacuate t s
    Shrunk s z.frames ∧ Chain X t a z.frames p c ∧
      z.work = z.heap ∧ z.heap ≤ 1+grants w s ∧ z.temp = 0 := by
  induction s generalizing a p c r with
  | nil => exact ⟨.nil,ch,rfl,Nat.le_refl _,rfl⟩
  | cons b bs ih =>
    obtain ⟨zone,f,A,cl,cb,prev,layer,space,eq⟩ := ch
    obtain ⟨lo,_,fit,tail⟩ := lay
    have young := Nat.le_trans age (Nat.pow_le_pow_right (n:=2) (by decide) lo)
    obtain ⟨down,base,_,cap,_⟩ := ih prev tail (by rw [Nat.pow_succ]; omega)
    obtain ⟨good,bill⟩ := sweep_ok zone layer base.index
    have load := frame_load zone layer space fit young
    have used := bill.frame (nil_region zone.axis) zone bal size (r:=b.rank) (by omega)
    rw [evacuate]
    refine ⟨.cons rfl ?_ down,⟨zone,f,A,cl,cb,base,good,space,eq⟩,rfl,?_,rfl⟩
    · simp only [Frame.items,good.here.payload.items (ord_jobs zone.order X f),
        layer.here.payload.items (ord_jobs zone.order X f)]
      exact Nat.le_refl _
    · simp only [grants]; omega

end Interval.Live
