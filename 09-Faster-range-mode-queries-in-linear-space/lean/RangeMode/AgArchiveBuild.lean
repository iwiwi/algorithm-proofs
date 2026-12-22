module

public import RangeMode.AgArchive

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Sweep (Pool)
open Thin

variable {I : Type} {e : Env I} {a : I → Band.Params} {p : I → Pool}
  {n t b z : I → Nat} {v : I → Mem}

theorem PoolValues.recordTable (h : PoolValues e a p) (u : Phases e a p (fun i => phaseLength (a i))) :
    Writes e (fun i => (a i).screen.delay*recordCount (a i)) (fun i => archive (a i) (p i))
      (fun i => graphBill (a i) 12) (fun i => 22*(a i).W) := by
  refine (Writes.times (w:=fun i => ledger (a i) (p i))
    (t:=fun i => graphBill (a i) 10) h.delayKnow (fun _ => bill_pos _ _) ?_).mono ?_
  · intro J g f j hf hj hi
    exact ((h.pull hf).phaseData (u.pull hf) hj (fun i =>
      Nat.lt_succ_of_lt (hi i))).records
  intro i
  rw [Nat.mul_comm]
  exact Nat.le_trans (Nat.mul_le_mul_left _
      (Nat.le_trans (Nat.le_succ _) (phaseRange _))) (Nat.le_of_eq (bill_shift _ _ _))

theorem recordTable_time (a : Band.Params) (k : Nat) :
    a.screen.delay*recordCount a≤graphBill a k :=
  Nat.le_trans (Nat.mul_le_mul (Nat.le_succ _) (count_pairs _)) (phaseTable_time _ _)

theorem Schedule.save (h : Schedule e a p)
    (ht : ∀ i, graphBill (a i) 12≤t i) (hn : ∀ i, n i≤t i)
    (hz : ∀ i, 32*(a i).W+b i≤z i)
    (run : ∀ {J : Type} {g : Env J} {f : J → I}, Refines e g f →
      Archive g (fun i => a (f i)) (fun i => p (f i)) →
      Writes g (fun i => n (f i)) (fun i => v (f i)) (fun i => t (f i)) (fun i => b (f i))) :
    Writes e n v t z := by
  refine (h.table.mono ht).usingTable (b:=fun i => 28*(a i).W+b i)
    (fun i => by have := phaseTable_W (a i); have := hz i; omega)
    (fun i => by have := phaseTable_W (a i); have := hz i; have := Wp (a i); omega)
    (fun i => Nat.le_trans (phaseTable_time _ _) (ht i)) hn ?_
  intro J g f hf hc
  have r := h.pull hf
  have u := hc.rows r.room r.phaseLength r.pairCount
  refine ((r.recordTable u).mono (fun _ => ht _)).usingTable (b:=fun i => b (f i))
    ?_ ?_ (fun _ => Nat.le_trans (recordTable_time _ _) (ht _)) (fun _ => hn _) ?_
  · intro i; have := recordTable_W (a (f i)); omega
  · intro i; have := recordTable_W (a (f i)); have := Wp (a (f i)); omega
  intro K l w hw hp
  have q := r.pull hw
  exact run (hf.trans hw)
    ⟨q.toPoolValues,u.pull hw,hp.rows q.room q.delayKnow q.recordCount⟩

end RangeMode.AG
