module
public import Reach.Phased

@[expose] public section

/-! Heap and credit arithmetic for arbitrary periods and integral upper bounds on per-operation work. -/
namespace Reach.Routine
open Word Model
variable {w s n t u i j k c a b p r D : Nat} {M N : Mem} {x y : Data} {d h : Term}
variable {o : Op n} {G : Graph n} {L : List (Fin n × Fin n)}

theorem epoch_eq (n c p r : Nat) : epoch n c p r = Alg.factor n c * (p*r) := by
  unfold epoch tick; ac_rfl

theorem FrameOK.base (q : FrameOK w D n c p r) : n+2 ≤ epoch n c p r := by
  rw [epoch_eq]
  exact Nat.le_trans q.period (Nat.le_mul_of_pos_left _ (Alg.factor_pos ..))

theorem FrameOK.pos (q : FrameOK w D n c p r) : 0 < p ∧ 0 < r ∧ 0 < tick n c r := by
  have a : 0 < p*r := Nat.lt_of_lt_of_le (by omega) q.period
  have u : 0 < p := Nat.pos_of_ne_zero (fun h => by simp [h] at a)
  have v : 0 < r := Nat.pos_of_ne_zero (fun h => by simp [h] at a)
  exact ⟨u,v,Nat.mul_pos (Alg.factor_pos ..) v⟩

theorem FrameOK.need (q : FrameOK w D n c p r) (u : i < p) :
    tick n c r ≤ epoch n c p r ∧ limit D n c p r i + 6 + 2*epoch n c p r < span D n c p r := by
  have h := q.base
  have z := q.pos
  have w : i * (8*tick n c r) ≤ 8*epoch n c p r := by
    rw [epoch,Nat.mul_left_comm 8]
    exact Nat.mul_le_mul_right _ (Nat.le_of_lt u)
  exact ⟨Nat.le_mul_of_pos_left _ z.1,by unfold limit span; omega⟩

theorem FrameOK.raw (q : FrameOK w D n c p r) (l : j ≤ 7*n) (x : t ≤ epoch n c p r) :
    D+2*j ≤ floorAt D n ∧ floorAt D n + 6*j+4+2*t ≤ top D n c p r ∧
      top D n c p r < span D n c p r := by
  have := q.base
  unfold top span floorAt; unfold top floorAt; omega

theorem FrameOK.space (q : FrameOK w D n c p r) :
    5+n ≤ span D n c p r ∧ span D n c p r ≤ D+100*epoch n c p r := by
  have := q.base
  unfold span top floorAt; omega

theorem limit_succ (D n c p r i : Nat) :
    limit D n c p r (i+1) = limit D n c p r i + 8*tick n c r := by
  unfold limit; rw [Nat.succ_mul,Nat.add_assoc]

theorem FrameOK.warm (q : FrameOK w D n c p r) (u : i < p) (z : M ptr ≤ limit D n c p r i)
    (b : t ≤ tick n c r) :
    M ptr+6+2*t < span D n c p r ∧ M ptr+6+2*t ≤ limit D n c p r (i+1) ∧
    10*t+30+5+charge n c r (i+1) ≤ charge n c r i + allowance n c r := by
  have := q.need u
  have := q.pos
  rw [limit_succ,charge,charge,Nat.succ_mul i,allowance]
  omega

theorem FrameOK.resetTime (q : FrameOK w D n c p r) (e : i+1=p) (l : j ≤ 7*n)
    (a : t ≤ epoch n c p r) (b : u ≤ epoch n c p r) :
    10*t+38*j+10*u+58+5 ≤ charge n c r i + allowance n c r := by
  have z := q.base
  have h : 400*epoch n c p r = charge n c r i + 400*tick n c r := by
    unfold epoch charge
    rw [←e,Nat.mul_left_comm 400,Nat.succ_mul i]
  unfold allowance; omega

theorem FrameOK.initTime (q : FrameOK w D n c p r) (l : j ≤ 7*n) (a : t ≤ epoch n c p r) :
    5+2*j ≤ span D n c p r ∧ 39*j+10*t+32+1+5+2*j ≤ 400*epoch n c p r := by
  have z := q.base
  unfold span top; omega

end Reach.Routine
