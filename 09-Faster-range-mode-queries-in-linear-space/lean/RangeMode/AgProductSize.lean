module

public import RangeMode.AgLeafPlan

@[expose] public section

namespace RangeMode.AG
open Rule Bulk Packet

set_option exponentiation.threshold 1024

def innerSize (a : Band.Params) := a.b+a.r+(a.v+2*a.r)
def periods (a : Band.Params) := a.c.rounds a.q (innerSize a)

theorem period_bound (a : Band.Params) : a.c.unit*periods a ≤ innerSize a :=
  (a.c.round_bounds ..).2.1

theorem inner_small (a : Band.Params) : innerSize a ≤ a.L := Nat.le_trans a.ord (Nat.le_add_right ..)

theorem k_small (a : Band.Params) : a.H.k≤a.q :=
  Nat.le_trans ((a.c.summary a.q (innerSize a) 0).2.2.2.2.2.2) (Nat.min_le_left ..)

theorem k_succ (a : Band.Params) : a.H.k+1≤a.Z := by
  have := k_small a
  have := a.ample; have := a.tp
  exact Nat.le_trans (by omega : a.H.k+1≤a.q+a.b) a.scope

theorem k_pos (a : Band.Params) : 0<a.H.k := by
  have hw := a.H_bound.2.2.1
  have hp := Nat.le_trans a.wide (Nat.le_self_pow (by decide : 1024≠0) a.Z)
  apply Nat.pos_of_ne_zero
  intro h
  rw [h,Nat.pow_zero] at hw
  omega

theorem period_pos (a : Band.Params) : 0<periods a := by
  have h : 0<8*a.c.G*periods a := k_pos a
  exact Nat.pos_of_mul_pos_left h

theorem unit_small (a : Band.Params) : a.c.unit≤a.L :=
  Nat.le_trans (Nat.le_mul_of_pos_right _ (period_pos a))
    (Nat.le_trans (period_bound a) (inner_small a))

theorem period_k (a : Band.Params) : periods a≤a.H.k :=
  Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) a.c.G_pos)

theorem h_depth (a : Band.Params) : dim a.c*a.H.depth ≤ innerSize a :=
  exp_limit a.c _ _

theorem depth_small (a : Band.Params) : a.H.depth≤innerSize a :=
  Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) (h_depth a)

theorem count_power (a : Band.Params) : (count a.c.m)^a.H.depth ≤ a.d := by
  rw [←a.d_eq]
  apply Nat.le_trans (Nat.pow_le_pow_left (count_bound _) _)
  rw [←Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (h_depth a)

theorem tile_size (a : Band.Params) : a.c.M≤a.N := by
  have h : a.c.M^a.H.k ≤ a.d := by
    rw [Core.M,←Nat.pow_mul]
    exact count_power a
  exact Nat.le_trans (Nat.le_self_pow (Nat.ne_of_gt (k_pos a)) _)
    (Nat.le_trans h (Nat.le_trans a.dq a.QN))

structure Extent (a : Band.Params) (H : Index) (q : Nat) : Prop where
  row : q*H.t.R^H.k=a.Q
  col : H.lanes*H.t.D^H.k=a.d
  M : H.t.M=a.c.M
  K : H.k=a.H.k
  S : H.s=periods a

theorem extentA (a : Band.Params) : Extent a a.H.A a.H.r :=
  ⟨a.H.aDims.1.trans (a.framed.1.trans a.GQ),
    a.H.aDims.2.trans (a.framed.2.2.trans a.dim),rfl,rfl,rfl⟩

theorem extentB (a : Band.Params) : Extent a a.H.B a.H.c :=
  ⟨a.H.bDims.1.trans (a.framed.2.1.trans a.GQ),
    a.H.bDims.2.trans (a.framed.2.2.trans a.dim),rfl,rfl,rfl⟩

variable {a : Band.Params} {H : Index} {q : Nat}

theorem Extent.product (h : Extent a H q) :
    q*(H.C*H.L.raw^H.k)=a.Q*a.d := by rw [←H.input_eq,Index.input,h.row,h.col]

theorem Extent.qpos (h : Extent a H q) : 0<q :=
  Nat.pos_of_mul_pos_right (h.row.symm ▸ a.qp : 0<q*H.t.R^H.k)

theorem Extent.small (h : Extent a H q) :
    H.C*H.L.raw^H.k ≤ a.N^2 := by
  rw [Nat.pow_two]
  exact Nat.le_trans (Nat.le_mul_of_pos_left _ h.qpos)
    (Nat.le_trans (Nat.le_of_eq h.product) (Nat.mul_le_mul a.QN (Nat.le_trans a.dq a.QN)))

theorem Extent.raw (h : Extent a H q) : H.L.raw^H.k≤a.N^2 :=
  Nat.le_trans (Nat.le_mul_of_pos_left _ H.hc) h.small

theorem Extent.base (h : Extent a H q) : H.L.raw≤a.N^2 :=
  Nat.le_trans (Nat.le_self_pow (by rw [h.K]; exact Nat.ne_of_gt (k_pos a)) _) h.raw

theorem Extent.codes (h : Extent a H q) : 2^H.k≤a.N :=
  Nat.pow_le_pow_right (by decide) (Nat.le_trans (Nat.le_of_eq h.K)
    (Nat.le_trans (k_small a) (Nat.le_add_right ..)))

theorem Extent.vol (h : Extent a H q) : H.L.volume H.k H.s ≤ H.L.raw^H.k := by
  rw [Base.volume,←H.L.slice_size,Nat.mul_pow]
  apply Nat.mul_le_mul_left
  exact Nat.pow_le_pow_right H.L.hr (by rw [h.S,h.K]; exact period_k _)

theorem Extent.work (h : Extent a H q) : indexWords H ≤ a.N^4 := by
  have h1 : H.k+1 ≤ a.N := Nat.le_trans Nat.lt_two_pow_self h.codes
  have h2 := Nat.mul_le_mul_left H.C h.vol
  have h3 := Nat.mul_le_mul (Nat.mul_le_mul h.codes h1) (Nat.le_trans h2 h.small)
  unfold indexWords packetWords maskWords renderWords
  apply Nat.le_trans _ (Nat.le_trans h3 _)
  · exact Nat.le_of_eq (by ac_rfl)
  rw [←Nat.pow_two,←Nat.pow_add]; exact Nat.le_refl _

theorem leaf_small (a : Band.Params) : leafWords a.H ≤ a.N^5 := by
  have hp : 2≤a.N := Nat.le_trans (by decide : 2≤2^13) (Nat.pow_le_pow_right (by decide) (large a))
  apply Nat.le_trans (Nat.add_le_add (extentA a).work (extentB a).work)
  rw [Nat.pow_succ,←Nat.mul_two]; exact Nat.mul_le_mul_left _ hp

end RangeMode.AG
