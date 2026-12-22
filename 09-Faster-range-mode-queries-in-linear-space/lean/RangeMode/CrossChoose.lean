module

public import RangeMode.CrossQuery
public import RangeMode.DeepResult

@[expose] public section

namespace RangeMode.Cross
open Probe Packed Thin Digits Deep

structure Shape where
  e : Deep.Scheme
  j : Nat
  shift : e.v + 2*j = e.r
  big : e.r ≤ 2^j

theorem half {r : Nat} (h : 8 ≤ r) : 2*(r.log2+1) ≤ r := by
  have h1 : 3 ≤ r.log2 := by
    apply Nat.le_of_not_gt
    intro ha
    have hu : 2^(r.log2+1) ≤ 8 :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (show r.log2+1 ≤ 3 by omega)
    have : r < 2^(r.log2+1) := Nat.lt_log2_self
    omega
  have h2 (m : Nat) (hm : 3 ≤ m) : 2*(m+1) ≤ 2^m := by
    induction m with
    | zero => omega
    | succ a ih =>
      by_cases e : a = 2
      · subst a; decide
      · have := ih (by omega); rw [Nat.pow_succ]; omega
  exact Nat.le_trans (h2 _ h1) (Nat.log2_self_le (by omega))

def thresholdL (c : Bulk.Core) :=
  let k := 16*factor c
  factor c * (2*(256+k+Run.constant k^(2^k)))

theorem provision (c : Bulk.Core) {L : Nat} (hl : thresholdL c ≤ L) :
    ∃ b : Shape, b.e.c = c ∧ L ≤ b.e.L ∧ b.e.L ≤ L+1 ∧
      L ≤ 2*factor c*b.e.t ∧ b.e.S ≤ 2*(height L+1) ∧ 2^b.j ≤ 2*(L.log2+1) := by
  let f := factor c
  let k := 16*f
  let r := (L/f).log2
  let t := 2^r
  let u := (height t+1).log2+1
  let j := r.log2+1
  let v := r-2*j
  let d := (L+1-u-v)/2
  have hp : 16384 ≤ f := Nat.le_mul_of_pos_right _ c.unit_pos
  have h0 : 0 < f := by omega
  have ha : 2*(256+k+Run.constant k^(2^k)) ≤ L/f := (Nat.le_div_iff_mul_le h0).mpr
    (by rw [Nat.mul_comm]; exact hl)
  have hb : L/f < t*2 := by rw [show t*2=2^(r+1) from (Nat.pow_succ _ _).symm]; exact Nat.lt_log2_self
  have hr' : 8 ≤ r := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (show 256 ≤ t by omega)
  have hr : 5 ≤ r := by omega
  have hj : 2*j ≤ r := half hr'
  have hj' : r ≤ 2^j := Nat.le_of_lt Nat.lt_log2_self
  have hv : v+2*j=r := by unfold v; omega
  have hw : 4*r+4 ≤ t := width_slack hr
  have hlo : f*t ≤ L := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le h0).mp (Nat.log2_self_le (by omega))
  have hhi : L ≤ 2*f*t := by
    rw [Nat.mul_right_comm, Nat.mul_comm 2 t]
    exact Nat.le_of_lt ((Nat.div_lt_iff_lt_mul h0).mp hb)
  have hl' : 16384*t ≤ L := Nat.le_trans (Nat.mul_le_mul_right _ hp) hlo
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
  have hsplit : L ≤ 2*d+u+v ∧ 2*d+u+v ≤ L+1 := by unfold d; omega
  have hwide : 1024*c.unit*t ≤ d := by
    have hy : f*t = 16*(1024*c.unit*t) := by
      unfold f factor; rw [← Nat.mul_assoc,← Nat.mul_assoc]
    omega
  have hh' : 4*(2*d+u+v)+4 ≤ t*k := by
    have : t*k = 8*(2*f*t) := by
      unfold k
      rw [Nat.mul_comm t,← Nat.mul_assoc,← Nat.mul_assoc]
    omega
  have hz : 2*d+u+v ≤ 2^t := by
    have hm : t*k ≤ t*t := Nat.mul_le_mul_left _ (by omega)
    have hn : t*t ≤ 2^t := by
      change 2^r*2^r ≤ 2^t
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hg : Register (2*d+u+v) t := modulus_slack (k := k) (by dsimp [k]; omega) rfl hr
    (by omega) hh' (by omega)
  refine ⟨⟨⟨c,r,t,d,u,v,by omega,rfl,by omega,hwide,hz,hs,he,hg⟩,j,hv,hj'⟩,rfl,hsplit.1,hsplit.2,hhi,
    Nat.le_trans hu (Nat.mul_le_mul_left _ (Nat.succ_le_succ (height_mono (by omega)))),?_⟩
  change 2^(r.log2+1) ≤ _
  rw [Nat.pow_succ']
  have hrL : r < L.log2+1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.lt_of_le_of_lt (show 2^r ≤ L by omega) Nat.lt_log2_self)
  exact Nat.mul_le_mul_left _ (Nat.le_trans (Nat.log2_self_le (by omega)) (by omega))

end RangeMode.Cross
