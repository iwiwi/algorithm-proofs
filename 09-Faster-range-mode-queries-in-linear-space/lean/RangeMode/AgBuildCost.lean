module

public import RangeMode.AgGuarded

@[expose] public section

namespace RangeMode.AG
open RAM Machine

/-- The exponent e = 0 keeps just the simple preparation bound. -/
structure Charge (e C n t : Nat) : Prop where
  simple : t*parameter n ≤ C*n^2
  fast : FastPreparation C e n t

variable {e C D n t j k : Nat}

theorem Charge.mono (h : Charge e C n t) (hd : C≤D) (hj : j≤t) :
    Charge e D n j :=
  ⟨Nat.le_trans (Nat.mul_le_mul_right _ hj)
    (Nat.le_trans h.simple (Nat.mul_le_mul_right _ hd)),
   Nat.le_trans (Nat.pow_le_pow_left hj _) (Nat.le_trans h.fast (Nat.mul_le_mul_right _ hd))⟩

theorem param_le (hn : 0<n) : parameter n ≤ 2*n := by
  obtain ⟨_,hi⟩ := Deep.cutoff n hn
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2)
    (by omega)) hi

def overhead (e k C : Nat) := C+2*k+(k+1)^(2*e)*(C+1)

theorem Charge.overhead (h : Charge e C n t) (hn : 0<n) (k : Nat) :
    Charge e (AG.overhead e k C) n (k+t) := by
  constructor
  · have hk := Nat.mul_le_mul_left k (param_le hn)
    rw [← Nat.mul_assoc,Nat.mul_comm k 2] at hk
    have hs : n≤n^2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ hn
    rw [Nat.add_mul,Nat.add_comm (k*_)]
    exact Nat.le_trans (Nat.add_le_add h.simple (Nat.le_trans hk (Nat.mul_le_mul_left _ hs)))
      (by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (Nat.le_add_right ..))
  have hs : (max t 1)^(2*e)≤(C+1)*n^(3*e-1) := by
    rw [Nat.succ_mul C]
    cases t with
    | zero =>
      rw [Nat.max_eq_right (by decide : 0≤1),Nat.one_pow]
      exact Nat.le_trans (Nat.pow_pos hn) (Nat.le_add_left ..)
    | succ t =>
      rw [Nat.max_eq_left (Nat.succ_pos _)]
      exact Nat.le_trans h.fast (Nat.le_add_right ..)
  have hk : k+t≤(k+1)*(max t 1) := by
    rw [Nat.succ_mul]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right k (Nat.le_max_right ..)) (Nat.le_max_left ..)
  apply Nat.le_trans (Nat.pow_le_pow_left hk (2*e))
  rw [Nat.mul_pow]
  exact Nat.le_trans (Nat.mul_le_mul_left _ hs)
    (by rw [←Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.le_add_left ..))

def shortWork (e K n : Nat) :=
  let t := K+7+shortBuild n
  t*parameter n + t^(2*e)

theorem charge_short (hn : 0<n) (h : shortWork e k n≤C) :
    Charge e C n (k+7+shortBuild n) := by
  unfold shortWork at h; dsimp only at h
  exact ⟨Nat.le_trans (by omega : _ ≤ C) (Nat.le_mul_of_pos_right _ (Nat.pow_pos hn)),
    Nat.le_trans (by omega : _ ≤ C) (Nat.le_mul_of_pos_right _ (Nat.pow_pos hn))⟩

end RangeMode.AG
