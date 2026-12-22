module

public import RangeMode.WideBounds

@[expose] public section

namespace RangeMode.Cross
open Probe Packed Thin Digits Deep

namespace Wide

def factorW (c : Bulk.Core) (H : Nat) := factor c*H
def cutoffW (c : Bulk.Core) (H : Nat) :=
  let f := factorW c H
  let k := 32*f
  f * (2*(256+k+Run.constant k^(2^k)))

structure Choice (c : Bulk.Core) (H L T : Nat) (z : Wide) : Prop where
  core : z.b.e.c = c
  cap : z.b.e.Q*z.B = 2^L
  limit : z.b.e.L ≤ 2*L
  t : L ≤ 2*factorW c H*z.b.e.t
  i : z.b.e.S ≤ 2*(height L+1)
  j : z.b.J ≤ 2*(L.log2+1)
  small : z.B ≤ T
  large : T < 2*z.B ∨ z.b.e.L ≤ L+1

theorem provision (c : Bulk.Core) {H L T : Nat} (hH : 0 < H)
    (hl : cutoffW c H ≤ L) (hp : 0 < T) (hT : L ≤ H*T.log2) :
    ∃ z : Wide, Choice c H L T z := by
  let f := factorW c H
  let k := 32*f
  let r := (L/f).log2
  let t := 2^r
  let u := (height t+1).log2+1
  let j := r.log2+1
  let v := r-2*j
  let h := (L+u-v-2*r)/2
  let b := min T.log2 h
  let a := b+r-u
  let d := L-b-v-r
  have hu0 : 16384 ≤ factor c := Nat.le_mul_of_pos_right _ c.unit_pos
  have hbase : factor c ≤ f := Nat.le_mul_of_pos_right _ hH
  have h0 : 0 < f := by omega
  have ha : 2*(256+k+Run.constant k^(2^k)) ≤ L/f := (Nat.le_div_iff_mul_le h0).mpr
    (by rw [Nat.mul_comm]; exact hl)
  have hb : L/f < t*2 := by rw [show t*2=2^(r+1) from (Nat.pow_succ _ _).symm]; exact Nat.lt_log2_self
  have hr' : 8 ≤ r := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (show 256 ≤ t by omega)
  have hr : 5 ≤ r := by omega
  have hj : 2*j ≤ r := half hr'
  have hv : v+2*j=r := by unfold v; omega
  have hw : 4*r+4 ≤ t := width_slack hr
  have hlo : f*t ≤ L := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le h0).mp (Nat.log2_self_le (by omega))
  have hhi : L ≤ 2*f*t := by
    rw [Nat.mul_right_comm,Nat.mul_comm 2 t]
    exact Nat.le_of_lt ((Nat.div_lt_iff_lt_mul h0).mp hb)
  have hl' : 16384*t ≤ L := Nat.le_trans (Nat.mul_le_mul_right _ (by omega : 16384 ≤ f)) hlo
  have hs : height t+1 ≤ 2^u := Nat.le_of_lt Nat.lt_log2_self
  have hu : 2^u ≤ 2*(height t+1) := by
    rw [show u = (height t+1).log2+1 from rfl,Nat.pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.log2_self_le (by omega))
  have hh : height t ≤ r+1 := by
    have hh := height_log t
    rw [show t=2^r from rfl,Nat.log2_two_pow] at hh
    exact hh
  have he : 2^u ≤ t := by omega
  have hd : u < t := Nat.lt_of_lt_of_le Nat.lt_two_pow_self he
  have hf : factor c*t ≤ T.log2 := by
    apply Nat.le_of_mul_le_mul_left _ hH
    rw [← Nat.mul_assoc,Nat.mul_comm H]
    exact Nat.le_trans hlo hT
  have hz : factor c*t = 16*(1024*c.unit*t) := by unfold factor; rw [← Nat.mul_assoc,← Nat.mul_assoc]
  have hbt : 16384*t ≤ factor c*t := Nat.mul_le_mul_right _ hu0
  have hbl : factor c*t ≤ L := Nat.le_trans (Nat.mul_le_mul_right _ hbase) hlo
  have hu' : u ≤ b+r := by unfold b h; omega
  have hwide : 1024*c.unit*t ≤ a := by unfold a b h; omega
  have hsplit : a ≤ d := by unfold d a b h; omega
  have hscope : 2*d+u+v ≤ 2*L := by unfold d; omega
  have hreg : 4*(2*d+u+v)+4 ≤ t*k := by
    have : t*k = 16*(2*f*t) := by
      unfold k
      rw [Nat.mul_comm t,← Nat.mul_assoc,← Nat.mul_assoc]
    omega
  have hsmall : 2*d+u+v ≤ 2^t := by
    have hm : t*k ≤ t*t := Nat.mul_le_mul_left _ (by omega)
    have hn : t*t ≤ 2^t := by
      change 2^r*2^r ≤ 2^t
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hg : Register (2*d+u+v) t := modulus_slack (k := k) (by dsimp [k]; omega)
    rfl hr (by omega) hreg (by omega)
  let e : Deep.Scheme := ⟨c,r,t,d,u,v,by omega,rfl,by omega,by omega,hsmall,hs,he,hg⟩
  let p : Shape := ⟨e,j,hv,Nat.le_of_lt Nat.lt_log2_self⟩
  let z : Wide := ⟨p,a,d-a,Nat.add_sub_of_le hsplit,hwide⟩
  have hB : z.B = 2^b := by
    change 2^(a+u-r) = _
    unfold a; congr 1; omega
  refine ⟨z,rfl,?_,hscope,hhi,
    Nat.le_trans hu (Nat.mul_le_mul_left _ (Nat.succ_le_succ (height_mono (by omega)))),?_,?_,?_⟩
  · rw [hB]
    change 2^(d+v+r)*2^b = _
    rw [← Nat.pow_add]; congr 1; unfold d b h; omega
  · change 2^(r.log2+1) ≤ _
    rw [Nat.pow_succ']
    have hrL : r < L.log2+1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      (Nat.lt_of_le_of_lt (show 2^r ≤ L by omega) Nat.lt_log2_self)
    exact Nat.mul_le_mul_left _ (Nat.le_trans (Nat.log2_self_le (by omega)) (by omega))
  · rw [hB]
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.min_le_left _ _)) (Nat.log2_self_le (by omega))
  · rw [hB]
    by_cases hq : T.log2 ≤ h
    · left
      rw [show b = T.log2 from Nat.min_eq_left hq,← Nat.pow_succ']
      exact Nat.lt_log2_self
    · right
      change 2*d+u+v ≤ L+1
      unfold d b h; unfold h at hq; omega

end Wide

end RangeMode.Cross
