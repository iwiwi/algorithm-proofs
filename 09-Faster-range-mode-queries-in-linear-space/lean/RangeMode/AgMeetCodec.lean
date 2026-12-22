module

public import RangeMode.AgItemPosition

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Meet

variable {I : Type} {e : Env I} {a : I → Band.Params} {p : I → Meet.Shape} {j : I → Nat}

theorem sendSize (p : Meet.Shape) {j : Nat} (hj : j≤p.depth) :
    (p.send j).size≤p.Z^10 :=
  Nat.le_trans (Nat.le_mul_of_pos_left _ p.zp) (Meet.Shape.sent hj)

theorem LocalShape.codec (h : LocalShape e a p) (hj : Know e j) (hi : ∀ i, j i≤(p i).depth) :
    Codec e a (fun i => (p i).shape (j i)) := by
  refine Codec.ofLog h.toScalars (h.stats.a hj hi) h.stats.t hj.addr (fun _ => rfl)
    (fun i => Nat.le_of_eq (h.teq i)) ?_
  intro i; rw [←h.zeq]
  exact Nat.le_trans (Meet.Shape.descriptor (hi i)) ((p i).bigger (by decide))

theorem LocalShape.send (h : LocalShape e a p) (hj : Know e j) (hi : ∀ i, j i≤(p i).depth) :
    Codec e a (fun i => (p i).send (j i)) := by
  have hb := h.room.two.addr.mul hj.addr h.room
  have hu := (h.room.two.addr.add hj.addr h.room).add hb h.room
  refine Codec.ofLog h.toScalars (h.stats.a hj hi) h.stats.t hu ?_
    (fun i => Nat.le_of_eq (h.teq i)) ?_
  · intro i; change 4*2^(j i)*2^(2*j i)=2^(2+j i+2*j i)
    rw [Nat.pow_add,Nat.pow_add]
  intro i; rw [←h.zeq]; exact sendSize _ (hi _)

theorem LocalShape.replyWord (h : LocalShape e a p) (_hj : ∀ i, j i≤(p i).depth) :
    Word e (fun i => ((p i).stage (j i)).replies) := by
  apply h.nat
  intro i
  change 2^((p i).a (j i))≤_
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) ((p i).slots _))
    (Nat.le_trans (Nat.le_of_eq (h.zeq i)) (ZN _))

theorem LocalShape.stage (h : LocalShape e a p) (hj : Know e j) (hi : ∀ i, j i<(p i).depth) :
    Transformer e a (fun i => (p i).stage (j i)) := by
  have hu i := Nat.le_of_lt (hi i)
  have hs := hj.add h.room.one (h.stats.depthFit.le (fun i => Nat.succ_le_succ (hu _)))
  exact ⟨h.codec hj hu,h.codec hs hi,h.room.two,(h.stats.a hj hu).pow (h.replyWord hu)⟩

end RangeMode.AG
