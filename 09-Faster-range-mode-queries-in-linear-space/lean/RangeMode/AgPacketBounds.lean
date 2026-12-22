module

public import RangeMode.AgWriteIndex

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Bulk Packet

variable {a : Band.Params} {H : Index} {q : Nat} {F : Core → Nat}

theorem Side.buffer (h : Side a H q F) (hx : F a.c≤a.c.x+a.c.y)
    (hs : a.c.beta (F a.c)≤a.c.beta a.c.x+a.c.beta a.c.y) :
    rawSlots H≤a.d := by
  have hd : H.L.raw=H.g*H.r*(H.r^H.t.M) := by
    rw [Base.raw,H.split,Index.L,Tile.base_Z]; rfl
  rw [rawSlots,hd,h.ratio,h.group,h.M,h.K,← Nat.pow_add,a.c.beta_eq,
    ← Nat.pow_mul,←Nat.pow_add,←Nat.pow_mul,←a.d_eq]
  apply Nat.pow_le_pow_right (by decide)
  have hu : (F a.c+1)*a.c.h+a.c.beta (F a.c)*a.c.M≤a.c.U :=
    Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.succ_le_succ hx)) (Nat.mul_le_mul_right _ hs)
  apply Nat.le_trans (Nat.mul_le_mul_right _ hu)
  change a.c.U*a.c.K (periods a)≤innerSize a
  rw [show a.c.U*a.c.K (periods a)=a.c.unit*periods a by unfold Core.K Core.unit; ac_rfl]
  exact period_bound _

theorem Extent.maskRate (h : Extent a H q) :
    maskWork H.L H.k ≤ rawSlots H*a.Z^5 := by
  have hk : H.k+1≤a.Z := h.K ▸ k_succ a
  have ht : steps (H.k+1) H.k≤a.Z^2 := by
    rw [Nat.pow_two]; exact Nat.mul_le_mul hk hk
  apply Nat.le_trans (Nat.mul_le_mul hk (scale_by a (Nat.le_refl _) ht))
  rw [Nat.mul_left_comm,← Nat.pow_succ']
  exact Nat.mul_le_mul_left _ (a.power (by decide))

theorem Extent.setup (h : Extent a H q) : indexSetup H q≤productWork a := by
  have hu : 2^H.k≤tileSpan a := by
    rw [h.K]
    exact Nat.pow_le_pow_right (by decide)
      (Nat.le_trans (Nat.le_mul_of_pos_left _ a.c.h_pos)
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  unfold indexSetup packetSetup
  apply Nat.le_trans (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul hu h.maskRate)))
  have he := h.product
  change q*(H.C*rawSlots H)=_ at he
  calc
    _=q*(H.C*rawSlots H)*(tileSpan a*a.Z^5) := by ac_rfl
    _=a.Q*tileSpan a*a.Z^5*a.d := by rw [he]; ac_rfl
    _≤productWork a := Nat.mul_le_mul_right _ (Nat.le_trans
      (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (tileSpan_pos a)))
      (thin_tileSpan a (by decide)))

end RangeMode.AG
