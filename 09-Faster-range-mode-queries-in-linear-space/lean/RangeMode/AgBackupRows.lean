module

public import RangeMode.AgBackupBlocks

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Probe Ladder

def reserveCost {a : Band.Params} (z : Geometry a) (A : List Nat) (x : Nat) :=
  a.G*edgeWork a 2+a.d*z.grid.backupRowSize (a.common.P A) x

def backupCost {a : Band.Params} (z : Geometry a) (A : List Nat) :=
  graphBill a 2+a.d*z.grid.extra (a.common.P A)

theorem storage_cost (a : Band.Params) (w : Tape) (c : Nat) :
    a.G+total a.G (fun i => c+a.d*w i)≤a.G*c+a.d*storage a.G w := by
  rw [total_add,total_const,total_scale,storage,Nat.mul_add]
  have := Nat.le_mul_of_pos_left a.G a.dp; omega

theorem backup_bound {a : Band.Params} (z : Geometry a) (A : List Nat) :
    a.G+total a.G (reserveCost z A)≤backupCost z A := by
  unfold reserveCost backupCost
  rw [←edge_bill,pairCount,Nat.mul_assoc]
  exact storage_cost _ _ _

variable {I : Type} {e : Env I} {a : I → Band.Params} {A : I → List Nat}
  {z : ∀ i, Geometry (a i)} {x y s : I → Nat}

theorem Both.backupBlock (h : Both e a A z)
    (hx : Know e x) (hi : ∀ i, x i<(a i).G) (hy : Know e y) (hl : ∀ i, y i<(a i).G) :
    Writes e (fun i => (z i).grid.backupWidth ((a i).common.P (A i)) (x i) (y i))
      (fun i => (z i).grid.backupBlock ((a i).common.P (A i)) (x i) (y i))
      (fun i => blockCost (z i) (A i) (x i) (y i)) s := by
  have hu := h.lost hx hi hy hl
  apply Writes.join (Writes.single h.room (hu.bit.mono (fun _ => Nat.le_add_right ..)))
  refine (Writes.gated hu (h.winnerGrid hx hi hy hl)).mono ?_
  intro i
  unfold Twin.Grid.backupWidth
  apply Nat.add_le_add_left
  rw [Nat.mul_add,Nat.mul_one]
  apply Nat.le_trans _ (Nat.le_add_left ..)
  change _ ≤ (a i).d*(bit ((z i).grid.lost ((a i).common.P (A i)) (x i) (y i)) *
    ((a i).M*(a i).M))
  exact Nat.le_of_eq (by ac_rfl)

theorem Both.backupRow (h : Both e a A z)
    (hx : Know e x) (hi : ∀ i, x i<(a i).G) :
    Writes e (fun i => (z i).grid.backupRowSize ((a i).common.P (A i)) (x i))
      (fun i => (z i).grid.backupRow ((a i).common.P (A i)) (x i))
      (fun i => reserveCost (z i) (A i) (x i)) s := by
  apply Writes.mono (Pieces.assemble (τ:=fun i => blockCost (z i) (A i) (x i)) _ h.G)
  · exact fun _ => storage_cost _ _ _
  intro J g f y hf hy hl
  exact (h.pull hf).backupBlock (hx.pull hf) (fun _ => hi _) hy hl

theorem Both.backup (h : Both e a A z) :
    Writes e (fun i => (z i).grid.extra ((a i).common.P (A i)))
      (fun i => (z i).grid.backupWrite ((a i).common.P (A i)))
      (fun i => backupCost (z i) (A i)) s := by
  refine (Pieces.assemble (τ:=fun i => reserveCost (z i) (A i)) ?_ h.G).mono
    (fun _ => backup_bound ..)
  intro J g f x hf hx hi
  exact (h.pull hf).backupRow hx hi

end RangeMode.AG
