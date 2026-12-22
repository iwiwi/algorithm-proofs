module

public import RangeMode.AgBoth

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Sift (Acc Pass Circuit Inputs Wires)
open Thin Probe

def logRows (p : Circuit) (m : Wires) (w : Rows) : Rows :=
  fun j => bundle (p.n j) (p.exec m w j).val

def logData (p : Circuit) (m : Wires) (w : Rows) :=
  bundle (p.depth+1) (logRows p m w)

def pass (p : Circuit) (m : Wires) (w : Rows) (j : Nat) :=
  (p.z j).advance (p.n (j+1)) (m.tab j) (m.left j) (m.right j) (p.exec m w j).val

def passRate (p : Circuit) (m : Wires) (w : Rows) (t : Nat) : Nat → Nat
  | 0 => t
  | j+1 => (pass p m w j).time + p.liveWords m w (j+1)

def logRate (p : Circuit) (m : Wires) (w : Rows) (t : Nat) :=
  p.depth+1+total (p.depth+1) (passRate p m w t)

theorem log_size (p : Circuit) (m : Wires) (w : Rows) :
    (logData p m w).length=2*(p.depth+1)+total (p.depth+1) (p.liveWords m w) := by
  rw [logData,bundle_length]
  simp only [logRows,bundle_length]; rfl

theorem input_cost (z : Pass) (n : Nat) (m l r : Mem) (w : Rows) :
    Sift.used (2*n) w ≤ (z.advance n m l r w).time := by
  simp only [Pass.advance,Pass.both_time,total_add,total_const,total_scale]
  rw [←total_add,Sift.double (f := fun i => (w i).length)]
  unfold Sift.used Sift.amount; omega

variable {p : Circuit} {m : Wires} {w : Rows} {j : Nat}

theorem pass_input (m : Wires) (w : Rows) (hj : j<p.depth) :
    p.liveWords m w j ≤ (pass p m w j).time := by
  rw [Circuit.liveWords,p.step j hj]
  exact input_cost ..

theorem exec_sum (m : Wires) (w : Rows) (hj : j≤p.depth) :
    16+256*j+total j (p.liveWords m w) ≤ (p.exec m w j).time := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    have hx := ih (by omega)
    have hh := pass_input m w hj
    rw [total,Circuit.exec]
    change _ ≤ 256 + (p.exec m w j).time + (pass p m w j).time
    omega

theorem total_step (j : Nat) (f : Tape) : total (j+1) f=total j f + f j := rfl

theorem pass_sum (p : Circuit) (m : Wires) (w : Rows) (t j : Nat) :
    total (j+1) (passRate p m w t) + 16+256*j+p.liveWords m w 0 =
      t+(p.exec m w j).time+total (j+1) (p.liveWords m w) := by
  induction j with
  | zero =>
    simp [total,passRate,Circuit.exec]
  | succ j ih =>
    rw [total,passRate,Circuit.exec,total_step _ (p.liveWords m w)]
    change _ = t+(256+(p.exec m w j).time+(pass p m w j).time) + _
    omega

theorem run_last (p : Circuit) (m : Wires) (w : Rows) (f : Tape) :
    (p.exec m w p.depth).time + p.liveWords m w p.depth + 64 ≤ (p.run m w f).time := by
  simp only [Circuit.run,Work.charge,Sift.winner,Sift.Format.gather,Circuit.liveWords]; omega

theorem log_bounds (p : Circuit) (m : Wires) (w : Rows) (t : Nat) (f : Tape) :
    (logData p m w).length+1 ≤ (p.run m w f).time ∧
    logRate p m w t ≤ t + 2*(p.run m w f).time := by
  have := pass_sum p m w t p.depth
  have := exec_sum m w (Nat.le_refl p.depth)
  have := run_last p m w f
  rw [log_size,logRate]
  rw [total_step _ (p.liveWords m w)] at *
  omega

end RangeMode.AG
