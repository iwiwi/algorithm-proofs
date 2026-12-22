module

public import RangeMode.DeepLayout

@[expose] public section

namespace RangeMode.Deep
open Probe Packed Thin Digits

namespace Scheme

theorem zp (e : Scheme) : 0 < e.Z := Nat.pow_pos (by decide)

theorem power {i j : Nat} (e : Scheme) (h : i ≤ j) : e.Z^i ≤ e.Z^j :=
  Nat.pow_le_pow_right e.zp h

theorem AQ (e : Scheme) : e.A ≤ e.Q :=
  Nat.le_trans (Nat.le_mul_of_pos_right _ e.tp) (Nat.le_trans (Nat.le_of_eq e.AD) e.DQ)

theorem xp (e : Scheme) : 0 < e.X := Nat.pow_pos (by decide)

theorem volume' (e : Scheme) : e.D^2*e.S*e.X = e.N := by
  rw [Nat.pow_two,← e.volume,e.F_eq]
  simp only [Nat.mul_assoc]

theorem square (e : Scheme) : e.Q*e.Q ≤ e.N*e.Z^2 := by
  have ht : e.t^2 ≤ e.Z := by
    have hr : 5 ≤ e.r := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      (Nat.le_trans e.ht (Nat.le_of_eq e.eq))
    have hh : 4*e.r+4 ≤ e.t := e.eq ▸ width_slack hr
    rw [Z,show e.t^2 = (2^e.r)^2 by rw [e.eq],← Nat.pow_mul,Nat.mul_comm e.r]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hx : e.X ≤ e.Z := Nat.le_trans (Nat.pow_le_pow_right (by decide) e.extra)
    (Nat.le_trans (Nat.le_of_eq e.eq.symm) e.tiny)
  have ha : e.D^2*e.X ≤ e.N := by
    rw [← e.volume']
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ e.sp)
  rw [e.Q_eq]
  apply Nat.le_trans _ (Nat.mul_le_mul ha (show e.X*e.t^2 ≤ e.Z^2 by
    rw [Nat.pow_two e.Z]; exact Nat.mul_le_mul hx ht))
  simp only [Nat.pow_two]
  exact Nat.le_of_eq (by ac_rfl)

def area (e : Scheme) (k : Nat) := e.G*e.Q*e.Z^k

theorem compressed {e : Scheme} {k : Nat} (hk : k ≤ 62) : e.area k ≤ e.N := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < e.M from Nat.pow_pos (by decide))
  rw [area,Nat.mul_right_comm, Nat.mul_right_comm e.G, e.GM]
  apply Nat.le_trans (Nat.mul_le_mul_right _ e.square)
  rw [e.M_eq,Nat.mul_assoc,← Nat.pow_add]
  exact Nat.mul_le_mul_left _ (e.power (by omega))

theorem rec_size {e : Scheme} {w : Nat} (hw : w ≤ e.t) : e.sim.recSize w ≤ e.Z^6 := by
  have h1 : e.Z ≤ e.Z^4 := by simpa using e.power (by decide : 1 ≤ 4)
  have h2 := e.power (by decide : 2 ≤ 4)
  have h3 : 32*e.Z^4 ≤ e.Z^6 := by
    rw [show (6:Nat)=2+4 by decide,Nat.pow_add]
    apply Nat.mul_le_mul_right
    have := e.tiny; have := e.ht
    exact Nat.le_trans (by omega : 32 ≤ e.Z) (by simpa using e.power (by decide : 1 ≤ 2))
  have hi : 2^(4*e.t+3) = e.Z^4*8 := by
    rw [Nat.pow_add,Nat.mul_comm 4,Nat.pow_mul]; rfl
  change 1+2^(4*e.t+3)*2+(e.Z*e.Z+w)+(1+w) ≤ _
  rw [hi,← Nat.pow_two]; have := e.tiny; have := e.ht; omega

theorem seed_le (e : Scheme) (k : Nat) : e.G*e.G ≤ e.area k :=
  Nat.le_trans (Nat.mul_le_mul_left _ e.GQ)
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos e.zp))

theorem step_size {e : Scheme} {w : Nat} (hw : w ≤ e.t) :
    e.sim.stepSize w ≤ 2*e.area 9 := by
  rw [Nat.two_mul,Sim.stepSize]
  refine Nat.add_le_add (e.seed_le _) ?_
  have hh : e.sim.H = e.Z^2 := by
    change 2^(2*e.t) = (2^e.t)^2
    rw [Nat.mul_comm 2,Nat.pow_mul]
  rw [hh]
  change e.Z^2*(e.A*(e.Z*(e.G*e.sim.recSize w))) ≤ _
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul e.AQ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ (rec_size hw)))))
  rw [area,show (9:Nat)=2+(1+6) by decide,Nat.pow_add,Nat.pow_add,Nat.pow_one]; exact Nat.le_of_eq (by ac_rfl)

theorem record_space {e : Scheme} {ws : List Nat} (hs : e.sim.safe ws) :
    e.sim.space ws ≤ ws.length * (2*e.area 9) := by
  induction ws with
  | nil => simp [Sim.space]
  | cons w ws ih =>
    rw [Sim.safe] at hs
    rw [Sim.space,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih hs.2.2) (step_size hs.1.hi)

theorem compare_space (e : Scheme) : e.sim.matchSpace ≤ 2*e.N := by
  have h : (stages e.t).length ≤ e.Z := by
    rw [stages_len]
    exact Nat.le_trans e.passes (Nat.le_trans e.slow e.tiny)
  have hs : e.sim.space (stages e.t) ≤ e.Z * (2*e.area 9) :=
    Nat.le_trans (record_space (stages_safe e.eq)) (Nat.mul_le_mul_right _ h)
  change e.Z*(e.Z*e.sim.space (stages e.t)) ≤ _
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hs))
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ (compressed (e := e) (by decide : 12 ≤ 62)))
  rw [area,area,show (12:Nat)=9+1+1+1 by decide,Nat.pow_succ e.Z (9+1+1),Nat.pow_succ e.Z (9+1),Nat.pow_succ e.Z 9]
  exact Nat.le_of_eq (by ac_rfl)

theorem assess (e : Scheme) : e.sim.costs ≤ 4*e.N := by
  have hh : e.sim.certSize ≤ 2*e.N := by
    change e.A*(e.Z*(e.G*2)) ≤ _
    apply Nat.le_trans (Nat.mul_le_mul_right _ e.AQ)
    apply Nat.le_trans _ (Nat.mul_le_mul_left _ (compressed (e := e) (by decide : 1 ≤ 62)))
    rw [area,Nat.pow_one]
    exact Nat.le_of_eq (by ac_rfl)
  have := e.compare_space
  unfold Sim.costs; omega

theorem charged (e : Scheme) : e.sim.charges ≤ 72000*e.B := by
  have ha : 0 < e.A := Nat.pow_pos (by decide)
  have hb := e.bp
  have hh : e.A ≤ e.B := Nat.le_trans (Nat.le_mul_of_pos_right _ e.sp) (Nat.le_of_eq e.AS)
  have hp : height e.t+1 ≤ e.S := e.passes
  have hu : e.S ≤ e.B := Nat.le_trans (Nat.le_mul_of_pos_left _ ha) (Nat.le_of_eq e.AS)
  have hx : (height e.t+1)*e.A ≤ e.B := by
    rw [Nat.mul_comm,← e.AS]; exact Nat.mul_le_mul_left _ hp
  change 256+(16+16*e.A+(stages e.t).length*(256+66000*e.A))+4224*e.A ≤ _
  rw [stages_len,Nat.mul_add,Nat.mul_left_comm (height e.t+1) 66000,Nat.mul_comm _ 256]
  omega

end Scheme

end RangeMode.Deep
