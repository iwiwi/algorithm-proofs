module

public import RangeMode.WideProduct

@[expose] public section

namespace RangeMode.Cross
open Probe Packed Thin Digits Deep

namespace Wide

theorem compare_le (u : Wide) (ws : List Nat) : u.sim.space ws ≤ u.b.e.sim.space ws := by
  induction ws with
  | nil => exact Nat.le_refl _
  | cons w ws ih =>
    rw [Sim.space,Sim.space]
    apply Nat.add_le_add _ ih
    rw [Sim.stepSize,Sim.stepSize]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ u.al)) _

theorem masks_le (u : Wide) : u.sim.costs ≤ u.b.e.sim.costs :=
  Nat.add_le_add (Nat.mul_le_mul_right _ u.al) (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ (u.compare_le _)))

theorem charged (u : Wide) : u.sim.charges ≤ 72000*u.B := by
  have ha : 0 < u.A := Nat.pow_pos (by decide)
  have hb := u.bp
  have hh : u.A ≤ u.B := Nat.le_trans (Nat.le_mul_of_pos_right _ u.b.e.sp) (Nat.le_of_eq u.AS)
  have hp : height u.b.e.t+1 ≤ u.b.e.S := u.b.e.passes
  have hu : u.b.e.S ≤ u.B := Nat.le_trans (Nat.le_mul_of_pos_left _ ha) (Nat.le_of_eq u.AS)
  have hx : (height u.b.e.t+1)*u.A ≤ u.B := by
    rw [Nat.mul_comm,← u.AS]; exact Nat.mul_le_mul_left _ hp
  change 256+(16+16*u.A+(stages u.b.e.t).length*(256+66000*u.A))+4224*u.A ≤ _
  rw [stages_len,Nat.mul_add,Nat.mul_left_comm (height u.b.e.t+1) 66000,Nat.mul_comm _ 256]
  omega

theorem time (u : Wide) :
    u.config.frame.highTime u.config.B+10000*u.config.B+3000 ≤ Shape.cost u.b.e.c*u.B := by
  have hh : u.frame.p.charges ≤ 72000*u.B := u.charged
  have ht := u.billing_cost
  have := u.bp
  have := u.classes_small
  rw [Nat.add_mul] at ht
  change u.frame.highTime u.B+10000*u.B+3000 ≤ _
  rw [Frame.highTime,Frame.selectTime,Shape.cost,Nat.add_mul,Nat.mul_assoc 4]
  omega

def overhead (p : Frame) (B : Nat) :=
  p.columnsSize B+(p.p.G*B+(p.brief+p.p.costs))

theorem upper_eq (p : Frame) (B : Nat) :
    p.upperSize B = overhead p B+p.prodCells := by
  unfold overhead Frame.upperSize Frame.contestSize Frame.windowCells Frame.selectCells
  omega

theorem over_le (u : Wide) : overhead u.frame u.B ≤ overhead u.b.e.frame u.b.e.B := by
  have hd : u.frame.p.D ≤ u.b.e.frame.p.D := by rw [u.frame_D,u.b.e.frame_D]; exact u.dl
  have hs : u.frame.shelfSize u.frame.p.D ≤ u.b.e.frame.shelfSize u.b.e.frame.p.D :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ hd) _
  have hp : u.frame.columnsSize u.B ≤ u.b.e.frame.columnsSize u.b.e.B :=
    Nat.add_le_add hd (Nat.add_le_add hd (Nat.add_le_add hs (Nat.mul_le_mul_right _ u.bl)))
  exact Nat.add_le_add hp (Nat.add_le_add (Nat.mul_le_mul_left _ u.bl)
    (Nat.add_le_add_left u.masks_le _))

theorem space (u : Wide) (n : Nat) : u.grid.words u.config n ≤ 5*n+623*u.b.e.N := by
  have hv := u.b.e.high_space
  rw [upper_eq] at hv
  have hh := u.over_le
  have := u.dl
  have := u.prod_space
  have := u.low
  change n+(n+(n+(n+n)))+
    (u.frame.p.D+(u.frame.upperSize u.B+u.grid.size))
      +256+u.b.e.L^2*256 ≤ _
  rw [u.frame_D,upper_eq]; omega

theorem rate (u : Wide) :
    u.b.e.N*u.B^2*u.b.e.t^3 = (u.b.e.Q*u.B)^2*u.b.e.S*u.b.J^2 := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.pow_pos u.yp : 0 < u.Y^2)
  rw [Nat.mul_right_comm _ (u.b.e.t^3),Nat.mul_assoc u.b.e.N,
    ← Nat.mul_pow,u.BY,Nat.mul_assoc,u.b.balance]
  rw [Nat.mul_right_comm _ (u.b.J^2) (u.Y^2),Nat.mul_right_comm _ u.b.e.S (u.Y^2),
    ← Nat.mul_pow,u.volume,Nat.pow_two u.b.e.N]
  exact by ac_rfl

end Wide

end RangeMode.Cross
