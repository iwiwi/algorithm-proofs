module

public import RangeMode.AgIndexGrid

@[expose] public section

namespace RangeMode.AG
open Bulk Packet

theorem index_size (H : Index) (a : Nat) : indexWords H ≤ H.time a := by
  unfold indexWords Index.time
  apply Nat.le_trans _ (Nat.le_add_left ..)
  apply Nat.mul_le_mul_left
  unfold Index.unitTime Base.time
  apply Nat.le_trans _ (Nat.le_trans (Nat.le_add_right ..)
    (Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..)))
  unfold packetWords maskWords renderWords
  apply Nat.mul_le_mul_left
  unfold Base.maskCost
  apply Nat.le_trans _ (Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..))
  apply Nat.mul_le_mul_right
  unfold Base.localCharge
  omega

theorem index_dot (H : Index) (a : Nat) : steps H.lanes (2^H.k) ≤ H.time a := by
  rw [steps,Index.lanes,Nat.mul_assoc]
  apply Nat.le_trans _ (Nat.le_add_left ..)
  apply Nat.mul_le_mul_left
  unfold Index.unitTime Base.time
  apply Nat.le_trans _ (Nat.le_trans (Nat.le_add_right ..)
    (Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..)))
  rw [Nat.mul_comm]
  have hp : 0<2^H.k := Nat.pow_pos (by decide)
  apply Nat.le_trans (Nat.mul_le_mul_right _ (by omega : 2^H.k+1≤2^H.k*2))
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  unfold Base.maskCost Index.width
  omega

theorem index_div (H : Index) : H.lanes ≤ indexWords H := by
  apply Nat.mul_le_mul_left
  apply Nat.le_trans (Base.volume_ge H.narrow H.k H.s)
  exact Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))

theorem inc_le {t y z : Nat} (ht : t≤y) (hp : 0<y) (hz : 2≤z) : t+1 ≤ y*z :=
  Nat.le_trans (by omega : t+1≤y*2) (Nat.mul_le_mul_left _ hz)

theorem step_le {k t z u y : Nat} (hz : 2≤z) (hk : k≤u) (ht : t≤y) (hp : 0<y) :
    steps k t ≤ u*(y*z) := Nat.mul_le_mul hk (inc_le ht hp hz)

theorem step_raise {k t z a : Nat} (hz : 2≤z) (hk : k≤z) (ht : t≤z^a) :
    steps k t ≤ z^(a+2) := by
  apply Nat.le_trans (step_le hz hk ht (Nat.pow_pos (by omega)))
  rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_comm z]; exact Nat.le_refl _

theorem step_raise_mul {k t z a b : Nat} (hz : 2≤z) (hb : 0<b) (ht : t≤b*z^a) :
    steps k t ≤ k*b*z^(a+1) := by
  apply Nat.le_trans (step_le hz (Nat.le_refl _) ht (Nat.mul_pos hb (Nat.pow_pos (by omega))))
  rw [Nat.pow_succ]; exact Nat.le_of_eq (by ac_rfl)

theorem render_rate {k z : Nat} (hz : 4≤z) (hk : k+1≤z) :
    renderRate k k (k+steps k k) ≤ z^5 := by
  have h2 : 2≤z := by omega
  have ha : steps k k ≤ z^2 := Nat.le_trans (Nat.mul_le_mul (by omega : k≤z) hk)
    (Nat.le_of_eq (Nat.pow_two z).symm)
  have ht : steps (k+1) k ≤ z^2 :=
    Nat.le_trans (Nat.mul_le_mul hk hk) (Nat.le_of_eq (Nat.pow_two z).symm)
  have hf : locateCost k k ≤ z^4 := step_raise h2 (by omega) ht
  have he : z^2 ≤ z^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hl := steps_ge k k
  have hh := Nat.mul_le_mul_left (z^4) hz
  rw [renderRate,Nat.pow_succ]
  omega

theorem index_rate (H : Index) {z : Nat} (hz : 4≤z) (hk : H.k+1≤z) :
    indexTime H ≤ indexWords H*z^11 := by
  have h2 : 2≤z := by omega
  have ha : steps (H.k+1) (renderRate H.k H.k (H.k+steps H.k H.k)) ≤ z^7 :=
    step_raise h2 hk (render_rate hz hk)
  have hb : steps (H.L.volume H.k H.s)
      (steps (H.k+1) (renderRate H.k H.k (H.k+steps H.k H.k))) ≤ H.L.volume H.k H.s*z^8 := by
    apply Nat.le_trans (step_le h2 (Nat.le_refl _) ha (Nat.pow_pos (by omega)))
    rw [Nat.pow_succ]; exact Nat.le_refl _
  have hc : maskTime H.L H.k H.s (steps H.k H.k) ≤ maskWords H.L H.k H.s*z^9 :=
    step_raise_mul h2 (Nat.mul_pos (Nat.pow_pos H.L.slice_pos) (Nat.pow_pos H.L.hr)) hb
  have hd : packetTime H.L H.k H.s (steps H.k H.k) ≤ packetWords H.L H.k H.s*z^10 :=
    step_raise_mul h2 (mask_pos ..) hc
  exact step_raise_mul h2 (packet_pos ..) hd

def leafWords (P : Product) := indexWords P.A+indexWords P.B

def leafWork (P : Product) :=
  indexTime P.A+indexTime P.B+steps P.z (2^P.k)

theorem leaf_fits (P : Product) (a : Nat) : leafWords P ≤ P.leafTime a :=
  Nat.le_trans (Nat.add_le_add (index_size _ a) (index_size _ a)) (Nat.le_add_right ..)

theorem leaf_charged (P : Product) : leafWords P ≤ leafWork P :=
  Nat.le_trans (Nat.add_le_add (index_le _) (index_le _)) (Nat.le_add_right ..)

theorem leaf_rate (P : Product) (a : Nat) {z : Nat} (hz : 4≤z) (hk : P.k+1≤z) :
    leafWork P ≤ P.leafTime a*z^12 := by
  have ha : P.A.k+1≤z := P.ak.symm ▸ hk
  have hb : P.B.k+1≤z := P.bk.symm ▸ hk
  have hi := Nat.add_le_add (index_rate P.A hz ha) (index_rate P.B hz hb)
  rw [←Nat.add_mul] at hi
  have hw := Nat.le_trans hi (Nat.mul_le_mul_right _ (leaf_fits P a))
  have hd := index_dot P.A a
  rw [P.az,P.ak] at hd
  have hs : steps P.z (2^P.k)≤P.leafTime a := Nat.le_trans hd
    (Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..))
  have hu := Nat.le_mul_of_pos_right (P.leafTime a) (Nat.pow_pos (by omega) : 0<z^11)
  have he := Nat.mul_le_mul_left (P.leafTime a*z^11) hz
  rw [leafWork,Nat.pow_succ,←Nat.mul_assoc]
  omega

end RangeMode.AG
