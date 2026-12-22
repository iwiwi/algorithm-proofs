module

public import RangeMode.BulkPlan

@[expose] public section

/-! Finite, simultaneous savings in space and query time.
Input values incur an access cost on demand. -/
namespace RangeMode.Bulk
open Thin Rule

namespace Core

theorem side_saving {n n' k q : Nat} (h : n * (2^(16*q))^k ≤ 2^(8*q*k) * n' ) :
    n * 2^(8*q*k) ≤ n' := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0 < 2) : 0 < 2^(8*q*k))
  apply Nat.le_trans _ h
  rw [Nat.mul_left_comm,← Nat.pow_add,← Nat.pow_mul]
  exact Nat.le_of_eq (by congr 2; grind)

set_option exponentiation.threshold 1024 in
theorem table_saving {p G N k : Nat} (hg : 0 < G)
    (h : p * (2^1024)^(G*k) ≤ N * 2^(256*(G*k))) : p * 2^k ≤ N := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 2) : 0 < 2^(256*(G*k)))
  apply Nat.le_trans _ h
  rw [Nat.mul_assoc,← Nat.pow_add,← Nat.pow_mul]
  have := Nat.le_mul_of_pos_left k hg
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

theorem body_bound {c : Core} {L B J : Nat} (hb : c.unit*J ≤ B) :
    let P := c.make L B J hb
    P.body * 2^P.k ≤ P.n * P.d + (P.w * P.d + P.n * P.w) := by
  intro P
  have ha : P.A.space P.r * 2^P.k ≤ P.n * P.d := side_saving (q := c.G) (k := J) P.aSpace
  have hy : P.B.space P.c * 2^P.k ≤ P.w * P.d := side_saving (q := c.G) (k := J) P.bSpace
  have ht := P.prodSpace c.ratio
  have hd : P.depth = 256*c.GJ J := c.depth_eq J
  rw [hd] at ht
  have hm : P.table * 2^P.k ≤ P.n * P.w := table_saving c.G_pos ht
  rw [Product.body,Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add ha (Nat.add_le_add hy hm)

def cost (c : Core) : Nat :=
  let A := c.side (left c.m) c.x 0 0 c.hr rfl
  let B := c.side (right c.m) c.y 0 0 c.hc rfl
  2000 + 64*(A.L.raw+B.L.raw)

theorem side_time (I : Index) (a : Nat) :
    I.time a ≤ (a + (600+64*I.L.raw)*(I.k+1)) * I.lanes *
      (2^I.k * I.g^I.k * I.r^I.s) := by
  apply Nat.le_trans (I.time_bound a)
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  simp only [Packet.Base.localCharge,Index.cost,Nat.mul_succ,Nat.add_mul]
  omega

theorem combine_time {a t u v k l r z : Nat} (hz : 0 < z)
    (hu : u ≤ (a+(600+64*l)*(k+1))*z*2^(33*t))
    (hv : v ≤ (a+(600+64*r)*(k+1))*z*2^(33*t)) :
    (u+v+24*(z+1)+140) ≤ (2*a+(2000+64*(l+r))*(k+1))*z*2^(33*t) := by
  have hp : 24*(z+1)+140 ≤ 800*(k+1)*z*2^(33*t) := by
    apply Nat.le_trans _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right 800 (Nat.succ_pos k)))
    omega
  rw [Nat.add_assoc (u+v)]
  apply Nat.le_trans (Nat.add_le_add (Nat.add_le_add hu hv) hp)
  exact Nat.le_of_eq (by grind)

theorem time_bound {c : Core} {L B J : Nat} (hb : c.unit*J ≤ B) (a : Nat) :
    let P := c.make L B J hb
    P.time a * 2^(210*c.GJ J) ≤ (2*a+c.cost*(P.k+1))*P.d := by
  intro P
  have hl := side_time P.A a
  have hr := side_time P.B a
  have el : 2^P.A.k * P.A.g^P.A.k * P.A.r^P.A.s ≤ 2^(33*c.GJ J) :=
    overhead (i := c.x) (Nat.le_add_right _ _) J
  have er : 2^P.B.k * P.B.g^P.B.k * P.B.r^P.B.s ≤ 2^(33*c.GJ J) :=
    overhead (i := c.y) (Nat.le_add_left _ _) J
  have ha := Nat.le_trans hl (Nat.mul_le_mul_left _ el)
  have hy := Nat.le_trans hr (Nat.mul_le_mul_left _ er)
  rw [P.az,P.ak] at ha
  rw [P.bz,P.bk] at hy
  have hz : 0 < P.z := P.az ▸ P.A.lanes_pos
  have ht : P.leafTime a + 140 ≤ (2*a+c.cost*(P.k+1))*P.z*2^(33*c.GJ J) :=
    combine_time hz ha hy
  have hd : P.depth = 256*c.GJ J := c.depth_eq J
  have hh : leaves P.depth P.s ≤ 2^(13*c.GJ J) := by
    rw [hd]; exact switched (c.GJ J)
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul ht hh))
  rw [Product.d,hd]
  have he : 2^(33*c.GJ J)*2^(13*c.GJ J)*2^(210*c.GJ J) = 2^(256*c.GJ J) := by
    rw [← Nat.pow_add,← Nat.pow_add]; congr 1; omega
  rw [← he]
  exact Nat.le_of_eq (by ac_rfl)

def rounds (c : Core) (L B : Nat) := min L B / c.unit

theorem round_bounds (c : Core) (L B : Nat) :
    c.unit*c.rounds L B ≤ L ∧ c.unit*c.rounds L B ≤ B ∧
    min L B < c.unit*(c.rounds L B + 1) := by
  have e : c.unit*c.rounds L B ≤ min L B := Nat.mul_div_le _ _
  have h := Nat.mod_lt (min L B) c.unit_pos
  have he : c.unit*c.rounds L B + min L B % c.unit = min L B := Nat.div_add_mod _ _
  rw [Nat.mul_succ]; omega

def product (c : Core) (L B : Nat) :=
  c.make L B (c.rounds L B) (c.round_bounds L B).2.1

theorem summary (c : Core) (L B a : Nat) :
    let P := c.product L B
    P.n = 2^L ∧ P.w = 2^L ∧ P.d = 2^B ∧
    P.body * 2^P.k ≤ 2^L*2^B + (2^L*2^B + 2^L*2^L) ∧
    P.time a * 2^P.k ≤ (2*a+c.cost*(P.k+1))*2^B ∧
    min L B < c.unit*(P.k+1) ∧ P.k ≤ min L B := by
  intro P
  obtain ⟨hl,hb,hj⟩ := c.round_bounds L B
  obtain ⟨hn,hw,hd⟩ := make_dims hl hb
  let J := c.rounds L B
  have hJ : J ≤ P.k := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) c.G_pos)
  have hk : P.k ≤ c.GJ J := Nat.le_mul_of_pos_left _ c.G_pos
  have hc : P.k ≤ c.unit*J :=
    Nat.le_trans (Nat.le_mul_of_pos_right _ c.U_pos)
      (Nat.le_of_eq (by change 8*c.G*J*c.U = 8*c.G*c.U*J; ac_rfl))
  refine ⟨hn,hw,hd,?_,?_,Nat.lt_of_lt_of_le hj (Nat.mul_le_mul_left _ (Nat.succ_le_succ hJ)),
    Nat.le_trans hc (Nat.le_min.mpr ⟨hl,hb⟩)⟩
  · rw [← hn,← hd]
    have h := body_bound (L := L) hb
    dsimp only at h
    rw [hw,← hn] at h
    exact h
  · have he : P.k ≤ 210*c.GJ J := by omega
    have ht := time_bound (L := L) hb a
    dsimp only at ht
    rw [hd] at ht
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) he)) ht

end Core
end RangeMode.Bulk
