module

public import RangeMode.AgGridSetup
public import RangeMode.AgScreenCodes

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe

variable {I : Type} {e : Env I} {a : I → Band.Params} {A : I → List Nat}
  {z : ∀ i, Geometry (a i)} {r : Bool} {l x j k : I → Nat}

theorem Directed.slot (h : Directed e a A z r)
    (hl : Know e l) (hu : ∀ i, l i<(a i).screen.delay)
    (hx : Know e x) (hi : ∀ i, x i<(a i).G)
    (hj : Know e j) (hj' : ∀ i, j i<(a i).w) :
    Know e (fun i => (((z i).grid.z r).row ((a i).common.P (A i)) (l i)).picked (x i) (j i)) := by
  have p := h.picks hl hu
  exact p.slot hj hj' hx (fun i => Nat.lt_of_lt_of_eq (hi _) (p.widthG i).symm)

theorem Directed.selected (h : Directed e a A z r)
    (hl : Know e l) (hu : ∀ i, l i<(a i).screen.delay)
    (hx : Know e x) (hi : ∀ i, x i<(a i).G)
    (hj : Know e j) (hj' : ∀ i, j i<(a i).w) :
    Know e (fun i => ((z i).grid.z r).selectedRef ((a i).common.P (A i)) (l i) (x i) (j i)) := by
  have p := h.picks hl hu
  exact p.selected hj hj' hx (fun i => Nat.lt_of_lt_of_eq (hi _) (p.widthG i).symm)

theorem Geometry.selected_lt {a : Band.Params} (z : Geometry a) (A : List Nat) (r : Bool)
    (l x j : Nat) : (z.grid.z r).selectedRef (a.common.P A) l x j<a.G :=
  Nat.lt_of_lt_of_eq (Sweep.Pool.ref_lt ..) (((z.grid.z r).same (a.common.P A) l).1)

theorem Directed.touched (h : Directed e a A z r)
    (hl : Know e l) (hu : ∀ i, l i<(a i).screen.delay)
    (hx : Know e x) (hi : ∀ i, x i<(a i).G)
    (hj : Know e j) (hj' : ∀ i, j i<(a i).w) (hk : Know e k) :
    Test e (fun i => ((z i).grid.z r).touched ((a i).common.P (A i)) (l i) (x i) (j i) (k i))
      (fun i => (a i).Z) := by
  have hb := h.selected hl hu hx hi hj hj'
  have hm i := (z i).selected_lt (A i) r (l i) (x i) (j i)
  have ht := h.pairHit (h.left r hx hb) (fun i => (z i).left_lt r (hi i) (hm i))
    (h.right r hx hb) (fun i => (z i).right_lt r (hi i) (hm i)) hk
  have hp := Flag.lt h.room (h.slot hl hu hx hi hj hj') h.cap
  exact (hp.atTime _).and ht

theorem Directed.patch (h : Directed e a A z r)
    (hl : Know e l) (hu : ∀ i, l i<(a i).screen.delay)
    (hx : Know e x) (hi : ∀ i, x i<(a i).G) (hk : Know e k) :
    Test e (fun i => ((z i).grid.z r).patch ((a i).common.P (A i)) (l i) (x i) (k i))
      (fun i => (a i).Z^3) := by
  refine (Test.any (t:=fun i => (a i).Z)
    (b:=fun i j => ((z i).grid.z r).touched ((a i).common.P (A i)) (l i) (x i) j (k i))
    h.room h.w ?_).mono ?_
  · intro J g f j hf hj hj'
    exact (h.pull hf).touched (hl.pull hf) (fun _ => hu _) (hx.pull hf)
      (fun _ => hi _) hj hj' (hk.pull hf)
  exact fun _ => step_by _ (Nat.le_trans (w_Z _) (Nat.le_of_eq (Nat.pow_one _).symm))
    (Nat.le_of_eq (Nat.pow_one _).symm)

end RangeMode.AG
