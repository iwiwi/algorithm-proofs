module

public import RangeMode.BandBook
public import RangeMode.WideChoose

@[expose] public section

namespace RangeMode.Band
open Probe Packed Thin Digits Deep Fringe Ladder Sweep

open Cross.Wide (factorW cutoffW)

structure Choice (c : Bulk.Core) (H L T : Nat) (z : Params) : Prop where
  core : z.c = c
  top : z.L = L
  t : L ≤ 2*factorW c H*z.t
  w : z.t ≤ 2*(L.log2+1)*z.w
  small : z.B ≤ T
  large : T < 2*z.B ∨ z.W ≤ 2*2^L

theorem logbound {r : Nat} (hr : 128 ≤ r) : 8*(r.log2+1)+4 ≤ r := by
  have hu : 7 ≤ r.log2 := by
    exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      (Nat.lt_of_le_of_lt (show 2^7 ≤ r from hr) Nat.lt_log2_self))
  have hd (i : Nat) (hi : 7 ≤ i) : 8*(i+1)+4 ≤ 2^i := by
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases h : i=6
      · subst i; decide
      have := ih (by omega)
      rw [Nat.pow_succ]; omega
  exact Nat.le_trans (hd _ hu) (Nat.log2_self_le (by omega))

def exponent (f L : Nat) :=
  let r := (L/f).log2
  (L-r-((r-(r.log2+1))+2*r))/2

def construct (c : Bulk.Core) {H L T : Nat} (hH : 0 < H)
    (hl : cutoffW c H ≤ L) (hp : 0 < T) (hT : L ≤ H*T.log2) :
    {z : Params // Choice c H L T z ∧ z.b=min T.log2 (exponent (factorW c H) L) ∧
      z.r=(L/factorW c H).log2 ∧ z.v=z.r-(z.r.log2+1) ∧ factorW c H*z.t≤L ∧ L≤z.t*z.t} := by
  let f := factorW c H
  let k := 32*f
  let r := (L/f).log2
  let t := 2^r
  let u := r.log2+1
  let v := r-u
  let h := (L-r-(v+2*r))/2
  let b := min T.log2 h
  let q := L-b
  have hu0 : 16384 ≤ factor c := Nat.le_mul_of_pos_right _ c.unit_pos
  have hbase : factor c ≤ f := Nat.le_mul_of_pos_right _ hH
  have h0 : 0 < f := by omega
  have ha : 2*(256+k+Run.constant k^(2^k)) ≤ L/f := (Nat.le_div_iff_mul_le h0).mpr
    (by rw [Nat.mul_comm]; exact hl)
  have hb : L/f < t*2 := by rw [show t*2=2^(r+1) from (Nat.pow_succ _ _).symm]; exact Nat.lt_log2_self
  have hr' : 8 ≤ r := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (show 256 ≤ t by omega)
  have hbig : 128 ≤ r := by
    have hk : 128 ≤ k := by unfold k; omega
    have hK : 2 ≤ Run.constant k := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
    have hc := Nat.pow_le_pow_left hK (2^k)
    have hx : 2^128 ≤ 2^(2^k) := Nat.pow_le_pow_right (by decide)
      (Nat.le_trans hk (Nat.le_of_lt Nat.lt_two_pow_self))
    have hb' : 2^128 ≤ L/f := Nat.le_trans (Nat.le_trans hx hc) (by omega)
    exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      (Nat.lt_of_le_of_lt hb' Nat.lt_log2_self))
  have hr : 5 ≤ r := by omega
  have hw : 4*r+4 ≤ t := width_slack hr
  have hlo : f*t ≤ L := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le h0).mp (Nat.log2_self_le (by omega))
  have hhi : L ≤ 2*f*t := by
    rw [Nat.mul_right_comm,Nat.mul_comm 2 t]
    exact Nat.le_of_lt ((Nat.div_lt_iff_lt_mul h0).mp hb)
  have hl' : 16384*t ≤ L := Nat.le_trans (Nat.mul_le_mul_right _ (by omega : 16384 ≤ f)) hlo
  have hs : r ≤ 2^u := Nat.le_of_lt Nat.lt_log2_self
  have hu : 2^u ≤ 2*(r) := by
    rw [show u = (r).log2+1 from rfl,Nat.pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.log2_self_le (by omega))
  have he : 2^u ≤ t := by omega
  have hv : u+v=r := Nat.add_sub_of_le ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp he)
  have hf : factor c*t ≤ T.log2 := by
    apply Nat.le_of_mul_le_mul_left _ hH
    rw [← Nat.mul_assoc,Nat.mul_comm H]
    exact Nat.le_trans hlo hT
  have hz : factor c*t = 16*(1024*c.unit*t) := by unfold factor; rw [← Nat.mul_assoc,← Nat.mul_assoc]
  have hbt : 16384*t ≤ factor c*t := Nat.mul_le_mul_right _ hu0
  have hbl : factor c*t ≤ L := Nat.le_trans (Nat.mul_le_mul_right _ hbase) hlo
  have hwide : 1024*c.unit*t ≤ b := by unfold b h; omega
  have hsplit : b+r+(v+2*r) ≤ q := by unfold q b h; omega
  have hsum : q+b = L := by unfold q b h; omega
  have hreg : 4*(q+b)+4 ≤ t*k := by
    have : t*k = 16*(2*f*t) := by
      unfold k
      rw [Nat.mul_comm t,← Nat.mul_assoc,← Nat.mul_assoc]
    omega
  have hsmall : q+b ≤ 2^t := by
    have hm : t*k ≤ t*t := Nat.mul_le_mul_left _ (by omega)
    have hn : t*t ≤ 2^t := by
      change 2^r*2^r ≤ 2^t
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hg : Register (q+b) t := modulus_slack (k := k) (by dsimp [k]; omega)
    rfl hr (by omega) hreg (by omega)
  have hj : 2^u*2^v=t := by rw [← Nat.pow_add,hv]
  let z : Params := ⟨c,q,b,r,v,t,hr',rfl,hsplit,
    Nat.le_trans (Nat.mul_le_mul_right _ hs) (Nat.le_of_eq hj),hwide,hsmall,by rw [show r-v=u by omega]; exact logbound hbig,hg⟩
  refine ⟨z,⟨rfl,hsum,hhi,?_,?_,?_⟩,rfl,rfl,rfl,hlo,Nat.le_trans hhi
    (by exact Nat.mul_le_mul_right t (by change 2*f ≤ t; unfold k at ha; omega))⟩
  · have hm : r ≤ L.log2 := Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      (Nat.lt_of_le_of_lt (by omega : t ≤ L) Nat.lt_log2_self))
    exact Nat.le_trans (Nat.le_of_eq hj.symm) (Nat.mul_le_mul_right _ (by omega))
  · exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.min_le_left _ _)) (Nat.log2_self_le (Nat.ne_of_gt hp))
  · by_cases hq : T.log2 ≤ h
    · left
      change T < 2*2^b
      rw [show b = T.log2 from Nat.min_eq_left hq,← Nat.pow_succ']
      exact Nat.lt_log2_self
    · right
      change 2^q*2^(q-r-(v+2*r)) ≤ 2*2^L
      rw [← Nat.pow_add,← Nat.pow_succ']
      apply Nat.pow_le_pow_right (by decide)
      unfold q b h; unfold h at hq; omega

theorem provision (c : Bulk.Core) {H L T : Nat} (hH : 0 < H)
    (hl : cutoffW c H ≤ L) (hp : 0 < T) (hT : L ≤ H*T.log2) :
    ∃ z : Params, Choice c H L T z :=
  ⟨(construct c hH hl hp hT).val,(construct c hH hl hp hT).property.1⟩

end RangeMode.Band
