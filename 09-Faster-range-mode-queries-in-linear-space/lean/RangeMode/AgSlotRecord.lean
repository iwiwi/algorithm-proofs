module

public import RangeMode.AgMarkedRefs

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Probe
open Sweep (Pool)

def pickTape (p : Pool) (j : Nat) : Mem := fun x => (p.picked x j : Int)
def recordSize (p : Pool) := p.P+1+p.G
def pickRecord (p : Pool) (j : Nat) := Thin.append (p.P+1) (greedyTape p j) (pickTape p j)

theorem greedy_low (p : Pool) : steps p.G p.P ≤ greedyWork p := by
  unfold greedyWork greedyTick
  apply Nat.le_trans _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos p.P))
  exact steps_le (Nat.le_refl _) (Nat.le_trans (Nat.le_succ _) (time_le_steps p.gp _))

theorem record_low (p : Pool) : recordSize p≤greedyWork p := by
  apply Nat.le_trans _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos p.P))
  apply Nat.le_trans _ (steps_le (Nat.le_refl _) (time_le_steps p.gp _))
  rw [steps,Nat.mul_succ]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ p.gp) _

variable {I : Type} {e : Env I} {a : I → Band.Params} {p : I → Pool}
  {j x : I → Nat}

theorem Marked.choice (h : Marked e a p j)
    (hc : Cached e (fun i => (p i).P+1) (fun i => greedyTape (p i) (j i)))
    (hx : Know e x) (hi : ∀ i, x i<(p i).G) :
    Eval e (fun i => (p i).picked (x i) (j i)) (fun i => (p i).P) := by
  have hu : Access e (fun i => (p i).P) (fun i => (p i).ref (j i)) (fun _ => 0) :=
    ⟨fun hf hk hl => (hc.pull hf).at hk (fun i => Nat.lt_succ_of_lt (hl i))⟩
  have hv : Access e (fun i => (p i).P) (fun i r =>
      bit ((onGraph (p i) (j i)).edge (x i) ((p i).ref (j i) r) 0)) (fun _ => 0) :=
    ⟨fun hf hk hl => (h.pull hf).edge (hx.pull hf) (fun _ => hi _)
      (hu.get hf hk hl) (fun _ => Pool.ref_lt ..)⟩
  exact (h.free h.capacity hu hx hi).ite (h.capacity.eval _)
    ((hv.argmax h.room h.capacity h.capacity_pos).mono
      (fun _ => Nat.le_of_eq (Nat.mul_one _)))

theorem Marked.record (h : Marked e a p j) :
    Writes e (fun i => recordSize (p i)) (fun i => pickRecord (p i) (j i))
      (fun i => greedyWork (p i)) (fun i => 4*((p i).P+1)+1) := by
  have hr i : (p i).P+1≤greedyWork (p i) := Nat.le_trans (Nat.le_add_right ..) (record_low _)
  apply h.greedy.usingTable (b:=fun _ => 0) (fun _ => by omega)
    (fun _ => by omega) hr (fun _ => record_low _)
  intro J g f hf hc
  apply ((hc.copy (h.room.pull hf) _).mono (fun _ => hr _)).join
  apply Writes.mono (Writes.nat (r:=fun i x => (p (f i)).picked x (j (f i)))
    (t:=fun i => (p (f i)).P) (h.columns.pull hf) _) (fun _ => greedy_low _)
  constructor
  intro K l m x hm hx hi
  exact (h.pull (hf.trans hm)).choice (hc.pull hm) hx hi

end RangeMode.AG
