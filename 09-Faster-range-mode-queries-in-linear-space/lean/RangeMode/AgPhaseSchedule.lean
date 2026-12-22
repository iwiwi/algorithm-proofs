module

public import RangeMode.AgPhaseRows

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Sweep (Pool)

def phaseTable (a : Band.Params) (p : Pool) := Thin.pack (pairCount a) (phaseTape a p)

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I} {a : I → Band.Params}
  {p : I → Pool} {n l : I → Nat}

abbrev Phases (e : Env I) (a : I → Band.Params) (p : I → Pool) (n : I → Nat) :=
  KnownRows e n (fun i => pairCount (a i)) (fun i => phaseTape (a i) (p i))

structure Schedule (e : Env I) (a : I → Band.Params) (p : I → Pool) : Prop
    extends PoolValues e a p where
  first : Writes e (fun i => pairCount (a i)) (fun i => edgeTape (a i) (p i).E)
    (fun i => graphBill (a i) 10) (fun i => 24*(a i).W)

theorem Schedule.pull (h : Schedule e a p) (hf : Refines e g f) :
    Schedule g (fun i => a (f i)) (fun i => p (f i)) :=
  ⟨h.toPoolValues.pull hf,h.first.pull hf⟩

theorem PoolValues.phaseData (h : PoolValues e a p) (u : Phases e a p n)
    (hl : Know e l) (hi : ∀ i, l i<n i) :
    PhaseData e a (fun i => phasePool (a i) (p i) (l i)) := by
  have hm := h.shift l
  refine ⟨hm,?_⟩
  intro J g f x hf hx hx'
  constructor
  intro K r t y ht hy hy'
  have hu := hf.trans ht
  have he i := hm.widthG (f (t i))
  exact (u.pull hu).edge (v:=fun i j => (phasePool (a (f (t i))) (p (f (t i))) j).E)
    (h.toScalars.pull hu) (hl.pull hu) (fun _ => hi _)
    (hx.pull ht) (fun i => Nat.lt_of_lt_of_eq (hx' _) (he i))
    hy (fun i => Nat.lt_of_lt_of_eq (hy' _) (he i))

theorem Schedule.row (h : Schedule e a p) (hn : Know e n) (u : Phases e a p n) :
    Writes e (fun i => pairCount (a i)) (fun i => phaseTape (a i) (p i) (n i))
      (fun i => graphBill (a i) 10) (fun i => 24*(a i).W) := by
  apply Writes.casesLE hn (Know.zero _)
  · apply (h.first.pull (e.on_refines (Subtype.val (p:=fun i => n i≤0)))).congr
    intro i j _
    rw [show n i.val=0 from Nat.eq_zero_of_le_zero i.property]
    rfl
  have hf := e.on_refines (Subtype.val (p:=fun i => 0<n i))
  have hj := (hn.pull hf).sub (h.room.one.pull hf)
  have hh := (h.pull hf).phaseData (u.pull hf) hj (fun i => Nat.sub_lt i.property (by decide))
  apply hh.next.congr
  intro i j _
  exact congrArg (fun n' => phaseTape (a i.val) (p i.val) n' j)
    (Nat.sub_add_cancel (show 1≤n i.val from i.property))

theorem Schedule.table (h : Schedule e a p) :
    Writes e (fun i => phaseLength (a i)*pairCount (a i)) (fun i => phaseTable (a i) (p i))
      (fun i => graphBill (a i) 12) (fun i => 30*(a i).W) := by
  refine (Writes.rowsHistory (v:=fun i => phaseTape (a i) (p i)) h.room h.phaseLength h.pairCount (h.boundN (k:=3) (by decide) ?_)
    (fun _ => Nat.succ_pos _) (fun i => Nat.mul_pos (a i).gp (a i).gp)
    (t:=fun i => graphBill (a i) 10) (b:=fun i => 24*(a i).W)
    (fun _ => phaseTable_time _ _) ?_ (fun hf hj _ u => (h.pull hf).row hj u)).mono ?_
  · intro i; rw [Nat.pow_succ' (n:=2)]; exact Nat.mul_le_mul (phaseN _) (pair_NN _)
  · intro i
    have := phaseTable_W (a i); have := pair_W (a i); have := Wp (a i); omega
  intro i
  rw [Nat.mul_comm]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (phaseRange _)) (Nat.le_of_eq (bill_shift _ _ _))

end RangeMode.AG
