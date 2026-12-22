module

public import RangeMode.AgTreeSize

@[expose] public section

namespace RangeMode.AG
open Rule Thin Bulk

variable {I : Type} {e : Env I} {a : I → Band.Params} {t s l : I → Nat}

theorem Timing.order (h : Timing e a) : Know e (fun i => AG.order (a i)) :=
  h.depth.add h.room.one (h.word (fun i => Nat.lt_of_le_of_lt (order_Z (a i)) (z_small _)))

theorem Timing.privateCount (h : Timing e a) :
    Know e (fun i => Rule.privateCount (a i).H.m) :=
  h.fixedNat (fun c => Rule.privateCount c.m) (h.nat (fun _ => private_N _))

theorem Timing.common (h : Timing e a) : Know e (fun i => Rule.common (a i).H.m) :=
  h.fixedNat (fun c => Rule.common c.m) (h.nat (fun _ => common_N _))

theorem Timing.count (h : Timing e a) : Know e (fun i => Bulk.count (a i).H.m) :=
  h.fixedNat (fun c => Bulk.count c.m) (h.nat (fun _ => count_N _))

theorem Timing.rowSize (h : Timing e a) : Know e (fun i => Rule.rowSize (a i).H.m) :=
  h.fixedNat (fun c => Rule.rowSize c.m) (h.nat
    (fun _ => Nat.le_trans (Nat.le_mul_of_pos_right _ (col_pos _)) (private_N _)))

theorem Timing.colSize (h : Timing e a) : Know e (fun i => Rule.colSize (a i).H.m) :=
  h.fixedNat (fun c => Rule.colSize c.m) (h.nat
    (fun _ => Nat.le_trans (Nat.le_mul_of_pos_left _ (row_pos _)) (private_N _)))

theorem Timing.power (h : Timing e a) (F : Core → Nat) (hf : ∀ c, F c≤c.x+c.y)
    (ht : Know e t) (hl : ∀ i, t i<AG.order (a i)) :
    Know e (fun i => (2^F (a i).c)^t i) := by
  have hw (i) : F (a i).c*t i≤(a i).L := Nat.le_trans
    (Nat.mul_le_mul (Nat.le_succ_of_le (hf _)) (Nat.le_of_lt_succ (hl i)))
    (Nat.le_trans (h_depth _) (inner_small _))
  exact (h.pow (h.times F ht (h.logWord hw)) (fun i => by have := hw i; omega)).congr
    (fun i => Nat.pow_mul ..)

theorem Timing.tall (h : Timing e a) (ht : Know e t) (hl : ∀ i, t i<AG.order (a i)) :
    Know e (fun i => AG.tall (a i) (t i)) := by
  have hp := h.power Core.x (fun _ => Nat.le_add_right ..) ht hl
  have hx : Know e (fun i => Rule.rowSize (a i).H.m ^ t i) := hp.congr
    (fun i => congrArg (fun v => v^t i) (a i).c.hr.symm)
  exact h.rows.mul hx (h.nat (fun i => height_N (hl i)))

theorem Timing.wide (h : Timing e a) (ht : Know e t) (hl : ∀ i, t i<AG.order (a i)) :
    Know e (fun i => wideAt (a i) (t i)) := by
  have hp := h.power Core.y (fun _ => Nat.le_add_left ..) ht hl
  have hx : Know e (fun i => Rule.colSize (a i).H.m ^ t i) := hp.congr
    (fun i => congrArg (fun v => v^t i) (a i).c.hc.symm)
  exact h.cols.mul hx (h.nat (fun i => width_N (hl i)))

theorem Timing.tree (h : Timing e a) :
    Recurrence e (fun i => AG.order (a i)) (fun i => nodesAt (a i))
      (fun i => Rule.privateCount (a i).H.m) (fun i => Rule.common (a i).H.m) (fun _ => 0) := by
  refine ⟨h.order,fun _ => Nat.succ_pos _,h.privateCount,h.common,Know.zero _,?_,
    fun _ _ => rfl,fun _ _ _ => rfl,?_⟩
  · constructor
    intro J g f j hf hj hl
    have b := h.pull hf
    have hw := b.square (x:=fun i => AG.tall (a (f i)) (j i)*wideAt (a (f i)) (j i))
      (fun i => by rw [Nat.pow_two]; exact Nat.mul_le_mul (height_N (hl i)) (width_N (hl i)))
    exact ((b.tall hj hl).mul (b.wide hj hl) hw).congr (fun i => by rw [nodesAt,full]; rfl)
  intro i j k hj _
  rw [h.width]
  exact Nat.lt_of_le_of_lt (nodes_N hj k) (limbs (by decide))

theorem Timing.paths (h : Timing e a) :
    Recurrence e (fun i => AG.order (a i)) (fun _ => leaves) (fun _ => 1) (fun _ => 6)
      (fun _ => 1) := by
  refine ⟨h.order,fun _ => Nat.succ_pos _,h.room.one,h.lit 6 (by decide),h.room.one,
    ⟨fun hf _ _ => (h.room.pull hf).one.congr (fun _ => by rw [leaves])⟩,fun _ _ => rfl,?_,?_⟩
  · intro i j k; rw [leaves,Nat.one_mul]
  intro i j k hj _
  rw [h.width]
  exact Nat.lt_of_le_of_lt (leaves_N hj k) (limbs (by decide))

end RangeMode.AG
