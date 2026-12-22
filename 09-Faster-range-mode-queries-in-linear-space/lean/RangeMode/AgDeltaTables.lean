module

public import RangeMode.AgDeltaKeys

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Probe

def permuteAt (back : Bool) (d : Nat) (v : VectorI) :=
  if back then Dense.rank d v else Dense.atRank d v

def deltaRows (a : Band.Params) (A : List Nat) (back : Bool) :=
  fun u h => permuteAt back a.d (differences a A u h)

def mapCharge (a : Band.Params) := a.d*a.Z^3

theorem map_pos (a : Band.Params) : 0<mapCharge a := Nat.mul_pos a.dp (Nat.pow_pos a.zp)

theorem gd_budget (a : Band.Params) {k : Nat} (h : k≤60) : a.G*a.d*a.Z^k≤a.W :=
  Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ a.dq)) (a.Garea h)

theorem gd_W (a : Band.Params) : a.G*a.d≤a.W := Nat.le_trans
  (Nat.mul_le_mul_left _ a.dq) a.gq

theorem map_cost (a : Band.Params) : a.Z*(a.G*mapCharge a)≤a.W := by
  rw [mapCharge,Nat.mul_left_comm,Nat.mul_left_comm a.Z,←Nat.pow_succ',
    ←Nat.mul_assoc]
  exact gd_budget _ (by decide)

variable {I : Type} {e : Env I} {a : I → Band.Params} {A : I → List Nat} {u h : I → Nat}

theorem Survey.orderRow (p : Survey e a A) (hu : Know e u) (hi : ∀ i, u i<(a i).Z)
    (hh : Know e h) (hl : ∀ i, h i<(a i).G) (back : Bool) :
    Writes e (fun i => (a i).d)
      (fun i k => (deltaRows (a i) (A i) back (u i) (h i) k : Int))
      (fun i => mapCharge (a i)) (fun i => 5*(a i).d) := by
  apply (Survey.delta p hu hi hh hl).sort p.toScalars p.d (fun _ => Band.Params.dp _)
    (fun _ => dN _) (fun _ _ => p.diffNarrow _ _ _ _)
    (fun i => Nat.mul_le_mul_left _ ((a i).power (by decide)))
    (fun _ => Nat.le_mul_of_pos_right _ (Nat.pow_pos (Band.Params.zp _)))
    (b:=fun _ => 0) (fun i => by have := (a i).dp; omega)
  intro J g f hf hs
  apply Writes.mono (Writes.nat (t:=fun i => (a (f i)).Z^2) (p.d.pull hf) _)
    (fun _ => scale_by _ (Nat.le_refl _) (Nat.le_refl _))
  constructor
  intro K l m j hm hj hjl
  have ht := hs.pull hm
  cases back with
  | false => exact (ht.keySorted (fun _ _ => p.diffNarrow _ _ _ _) hj hjl).eval _
  | true => exact ht.rank (fun _ _ => p.diffNarrow _ _ _ _) hj hjl

theorem Survey.maps (p : Survey e a A) (back : Bool) :
    Writes e (fun i => Dense.mapWords (a i).core)
      (fun i => Dense.mapData (a i).core (deltaRows (a i) (A i) back))
      (fun i => (a i).W) (fun i => 5*(a i).d) := by
  apply Writes.mono _ (fun i => map_cost (a i))
  apply Writes.times (t:=fun i => (a i).G*mapCharge (a i))
    p.Z (fun i => Nat.mul_pos (a i).gp (map_pos _))
  intro J g f u hf hu hi
  apply Writes.times (t:=fun i => mapCharge (a (f i))) (p.G.pull hf) (fun _ => map_pos _)
  intro K l m h hm hh hl
  exact (Survey.orderRow (p.pull (hf.trans hm)) (hu.pull hm) (fun _ => hi _) hh hl back).resize
    (fun _ => (frameD _).symm)

end RangeMode.AG
