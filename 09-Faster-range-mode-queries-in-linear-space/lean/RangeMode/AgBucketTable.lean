module

public import RangeMode.AgBucketBuild

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin

def bucketList {a : Band.Params} (z : Geometry a) (A : List Nat) (r : Bool) (l j c : Nat) :=
  pack z.grid.D (fun x => bucketRow z A r x (((z.grid.z r).row (a.common.P A) l).ref j c))

def bucketSlots {a : Band.Params} (z : Geometry a) (A : List Nat) (r : Bool) (l j : Nat) :=
  pack (a.G*z.grid.D) (bucketList z A r l j)

def bucketStep {a : Band.Params} (z : Geometry a) (A : List Nat) (r : Bool) (l : Nat) :=
  pack (slots a*(a.G*z.grid.D)) (bucketSlots z A r l)

def bucketTable {a : Band.Params} (z : Geometry a) (A : List Nat) (r : Bool) :=
  pack (a.w*(slots a*(a.G*z.grid.D))) (bucketStep z A r)

def bucketLength {a : Band.Params} (z : Geometry a) :=
  a.screen.delay*(a.w*(slots a*(a.G*z.grid.D)))

theorem bucket_time (a : Band.Params) :
    a.screen.delay*(a.w*(slots a*(a.G*edgeWork a 3)))≤a.W := by
  apply Nat.le_trans (Nat.mul_le_mul a.delay_le
    (Nat.mul_le_mul (w_Z _) (Nat.mul_le_mul (slots_Z _) (Nat.le_refl _))))
  apply Nat.le_trans _ (gd_budget a (by decide : 8≤60))
  unfold edgeWork
  rw [show a.Z^8=a.Z*(a.Z*(a.Z^3*a.Z^3)) by
    rw [←Nat.pow_add,←Nat.pow_succ',←Nat.pow_succ']]
  exact Nat.le_of_eq (by ac_rfl)

theorem bucket_space {a : Band.Params} (z : Geometry a) : bucketLength z≤a.W :=
  Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ (Nat.le_trans z.D_d (edge_d a 3)))))) (bucket_time _)

variable {I : Type} {e : Env I} {a : I → Band.Params} {A : I → List Nat}
  {z : ∀ i, Geometry (a i)} {l j c : I → Nat} {r : Bool}

theorem Directed.bucketList (h : Directed e a A z r)
    (hl : Know e l) (hi : ∀ i, l i<(a i).screen.delay) (hj : Know e j) (hj' : ∀ i, j i<(a i).w)
    (hc : Know e c) (hu : ∀ i, c i<slots (a i)) :
    Writes e (fun i => (a i).G*(z i).grid.D)
      (fun i => AG.bucketList (z i) (A i) r (l i) (j i) (c i))
      (fun i => (a i).G*edgeWork (a i) 3) (fun i => 8*(a i).W) := by
  have p := h.picks hl hi
  have hr := p.refKey hj hj' hc (fun i => by rw [p.capEq]; exact Nat.le_of_lt_succ (hu _))
  apply Writes.times h.G (fun _ => edge_pos _ _)
  intro J g f x hf hx hx'
  exact (h.pull hf).bucketRow r hx hx' (hr.pull hf)
    (fun _ => Nat.lt_of_lt_of_eq (Sweep.Pool.ref_lt ..) (p.widthG _))

theorem Directed.bucketSlots (h : Directed e a A z r)
    (hl : Know e l) (hi : ∀ i, l i<(a i).screen.delay) (hj : Know e j) (hj' : ∀ i, j i<(a i).w) :
    Writes e (fun i => slots (a i)*((a i).G*(z i).grid.D))
      (fun i => AG.bucketSlots (z i) (A i) r (l i) (j i))
      (fun i => slots (a i)*((a i).G*edgeWork (a i) 3)) (fun i => 8*(a i).W) := by
  apply Writes.times h.slots (fun i => Nat.mul_pos (a i).gp (edge_pos _ _))
  intro J g f c hf hc hu
  exact (h.pull hf).bucketList (hl.pull hf) (fun _ => hi _) (hj.pull hf) (fun _ => hj' _) hc hu

theorem Directed.bucketStep (h : Directed e a A z r)
    (hl : Know e l) (hi : ∀ i, l i<(a i).screen.delay) :
    Writes e (fun i => (a i).w*(slots (a i)*((a i).G*(z i).grid.D)))
      (fun i => AG.bucketStep (z i) (A i) r (l i))
      (fun i => (a i).w*(slots (a i)*((a i).G*edgeWork (a i) 3))) (fun i => 8*(a i).W) := by
  apply Writes.times h.w (fun i =>
    Nat.mul_pos (slots_pos _) (Nat.mul_pos (a i).gp (edge_pos _ _)))
  intro J g f j hf hj hj'
  exact (h.pull hf).bucketSlots (hl.pull hf) (fun _ => hi _) hj hj'

theorem Directed.bucketTable (h : Directed e a A z r) :
    Writes e (fun i => bucketLength (z i))
      (fun i => AG.bucketTable (z i) (A i) r)
      (fun i => (a i).W) (fun i => 8*(a i).W) := by
  refine Writes.mono (Writes.times h.delayKnow (fun i => Nat.mul_pos (a i).wp
    (Nat.mul_pos (slots_pos _) (Nat.mul_pos (a i).gp (edge_pos _ 3)))) ?_) (fun _ => bucket_time _)
  intro J g f l hf hl hi
  exact (h.pull hf).bucketStep hl hi

end RangeMode.AG
