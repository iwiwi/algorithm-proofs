module

public import RangeMode.AgPhaseData

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Sweep (Pool)

def recordTape (p : Pool) := Thin.pack (recordSize p) (pickRecord p)

variable {I : Type} {e : Env I} {a : I → Band.Params} {p : I → Pool} {n : I → Nat}

theorem PhaseData.round (h : PhaseData e a p) (u : Picks e a p n) (hn : ∀ i, n i≤(a i).w) :
    Writes e (fun i => recordSize (p i)) (fun i => pickRecord (p i) (n i))
      (fun i => graphBill (a i) 9) (fun i => 16*(a i).W) := by
  have ha i : (p i).G*(p i).G≤(a i).W := by rw [h.widthG]; exact pair_W _
  have hb i : (p i).G≤(a i).W := by rw [h.widthG]; exact Nat.le_trans (G_N _) (a i).NW
  refine (h.marks u hn).usingTable (b:=fun i => 4*((p i).P+1)+1) ?_ ?_ ?_ ?_ ?_
  · intro i; have := ha i; have := hb i; omega
  · intro i
    have hs : (p i).P+1≤(p i).G := by rw [h.capEq,h.widthG]; exact slotG _
    have := ha i; have := hb i; have := Wp (a i); omega
  · intro i; rw [h.widthG]; exact pair_bill _ _
  · intro i; exact Nat.le_trans (record_low _) (greedy_cost (h.widthG i) (h.capEq i))
  intro J g f hf hc
  have hm : Marked g (fun i => a (f i)) (fun i => p (f i)) (fun i => n (f i)) :=
    ⟨h.toPoolShape.pull hf,hc⟩
  exact hm.record.mono (fun _ => greedy_cost (h.widthG _) (h.capEq _))

theorem PhaseData.records (h : PhaseData e a p) :
    Writes e (fun i => recordCount (a i)) (fun i => recordTape (p i))
      (fun i => graphBill (a i) 10) (fun i => 22*(a i).W) := by
  have he i : (a i).w*recordSize (p i)=recordCount (a i) := by rw [h.size_eq]; rfl
  have hb i := Nat.le_trans (Nat.le_of_eq (he i)) (count_pairs _)
  refine Writes.resize (Writes.mono (Writes.rowsHistory h.room h.w h.length
    (h.square (fun i => Nat.le_trans (hb i) (pair_NN _))) (fun _ => Band.Params.wp _)
    (fun i => by rw [h.size_eq]; exact recordWidth_pos _)
    (t:=fun i => graphBill (a i) 9) (b:=fun i => 16*(a i).W)
    (fun i => Nat.le_trans (hb i) (pair_bill _ _)) ?_ ?_) ?_) he
  · intro i
    have := Nat.le_trans (hb i) (pair_W _)
    have := Nat.le_mul_of_pos_left (recordSize (p i)) (a i).wp
    have := Wp (a i); omega
  · intro J g f j hf _ hi hc
    exact (h.pull hf).round ⟨h.toPoolShape.pull hf,hc⟩ (fun _ => Nat.le_of_lt (hi _))
  intro i
  rw [Nat.mul_comm,←show graphBill (a i) 9*(a i).Z=graphBill (a i) 10 by
    simpa using bill_shift (a i) 9 1]
  exact Nat.mul_le_mul_left _ (w_Z _)

end RangeMode.AG
