module

public import Inv.Emit

@[expose] public section
namespace Inv.RAM

open E

def extendCode : Code :=
  .bind 10 (reg 7 * reg 6 + reg 8 / reg 4)
    (.bind 11 (reg 8 % reg 4)
      (.branch (less (reg 11) (reg 7)) lowCode highCode))

def cellCode : Code :=
  .bind 9 (reg 7 * reg 6 + reg 8)
    (.branch (less (reg 8) (reg 4)) emptyCode extendCode)

def tableCode : Code := .repeat 7 (reg 4) (.repeat 8 (reg 6) cellCode)

variable {q : Scale} {r : Tape} {m : Heap} {i a z : Nat}

/-- All indices below a specified address have already been filled. -/
def Ready (q : Scale) (m : Heap) (i : Nat) : Prop :=
  ∀ a, a < q.R → ∀ z, z < q.T → a*q.T+z < i → peek m (a*q.T+z) = cell q a z

theorem Ready.next (h : Ready q m (a*q.T+z)) (hz : z < q.T) :
    Ready q (emit m (a*q.T+z) (cell q a z)) (a*q.T+(z+1)) := by
  intro b hb x hx hi
  by_cases e : b*q.T+x = a*q.T+z
  · have he : b = a := by
      have eq (j l : Nat) (hl : l < q.T) : (j*q.T+l)/q.T = j := by
        rw [Nat.mul_comm j, Nat.add_comm, Nat.add_mul_div_left _ _ q.tpos,
          Nat.div_eq_of_lt hl, Nat.zero_add]
      calc
        b = (b*q.T+x)/q.T := (eq b x hx).symm
        _ = (a*q.T+z)/q.T := by rw [e]
        _ = a := eq a z hz
    subst b
    have hxz : x = z := by omega
    subst x
    exact peek_emit
  · rw [peek_else e]
    exact h b hb x hx (by omega)

theorem runExtend (ha : a < q.R) (hz : z < q.T) (hl : q.R ≤ z)
    (hr : r 4 = q.R) (ht : r 6 = q.T) (ra : r 7 = a) (rz : r 8 = z)
    (ri : r 9 = a*q.T + z) (h : Ready q m (a*q.T+z)) :
    Run q.w q.s extendCode r m (emit m (a*q.T+z) (cell q a z)) 60 := by
  have hi := small_cell ha hz
  have hP : z/q.R < z := Nat.div_lt_self (Nat.lt_of_lt_of_le q.rpos hl) q.rp
  have hJ := Nat.lt_trans hP hz
  have hj := small_cell ha hJ
  have hx := Nat.mod_lt z q.rpos
  have hA : Eval q.w q.s r m (reg 7) a := .regEq ra (q.small (Nat.le_trans (Nat.le_of_lt ha) q.rn))
  have hT : Eval q.w q.s r m (reg 6) q.T := .regEq ht (q.linear (by have := q.tn; omega))
  have hZ : Eval q.w q.s r m (reg 8) z := .regEq rz (q.linear (by have := q.tn; omega))
  have hR : Eval q.w q.s r m (reg 4) q.R := .regEq hr (q.small q.rn)
  have h1 := (hA.mul hT (q.addr (by omega))).add (hZ.div hR q.rpos) (q.addr hj)
  let r1 := put r 10 (a*q.T+z/q.R)
  have h2 : Eval q.w q.s r1 m (reg 8 % reg 4) (z%q.R) :=
    (Eval.regEq (by simp [r1, rz]) hZ.word).rem (.regEq (by simp [r1, hr]) hR.word) q.rpos
  let r2 := put r1 11 (z%q.R)
  have h3 : Eval q.w q.s r2 m (reg 11) (z%q.R) := .regEq put_eq h2.word
  have h4 : Eval q.w q.s r2 m (reg 7) a := .regEq (by simp [r2, r1, ra]) hA.word
  have prev := h a ha _ hJ (by omega)
  have f := cell_fits a hJ
  have g := cell_fits a hz
  by_cases hlt : z%q.R < a
  · rw [cell_low hl hlt] at g ⊢
    have run : Run q.w q.s lowCode r2 m _ 40 :=
      runLow hi hj hx (by simp [r2,r1,ri]) (by simp [r2,r1]) put_eq
        (by simp [r2,r1,hr]) prev f g
    exact (Run.bind h1 (.bind h2 (.yes (h3.lt h4 hlt) (by decide) run))).more (by decide)
  · have hn := Nat.le_of_not_gt hlt
    rw [cell_high hl hn] at g ⊢
    have run : Run q.w q.s highCode r2 m _ 40 :=
      runHigh hi hj hx ha (by simp [r2,r1,ri]) (by simp [r2,r1]) put_eq
        (by simp [r2,r1,hr]) (by simp [r2,r1,ra]) prev f g
    exact (Run.bind h1 (.bind h2 (.no (h3.ge h4 hn) run))).more (by decide)

theorem runCell (ha : a < q.R) (hz : z < q.T)
    (hr : r 4 = q.R) (ht : r 6 = q.T) (ra : r 7 = a) (rz : r 8 = z)
    (h : Ready q m (a*q.T+z)) :
    Run q.w q.s cellCode r m (emit m (a*q.T+z) (cell q a z)) 72 := by
  have hi := small_cell ha hz
  have hA : Eval q.w q.s r m (reg 7) a := .regEq ra (q.small (Nat.le_trans (Nat.le_of_lt ha) q.rn))
  have hT : Eval q.w q.s r m (reg 6) q.T := .regEq ht (q.linear (by have := q.tn; omega))
  have hZ : Eval q.w q.s r m (reg 8) z := .regEq rz (q.linear (by have := q.tn; omega))
  have h1 := (hA.mul hT (q.addr (by omega))).add hZ (q.addr hi)
  let r1 := put r 9 (a*q.T+z)
  have h2 : Eval q.w q.s r1 m (reg 8) z := .regEq (by simp [r1, rz]) hZ.word
  have h3 : Eval q.w q.s r1 m (reg 4) q.R := .regEq (by simp [r1, hr]) (q.small q.rn)
  by_cases hlt : z < q.R
  · rw [cell_zero a hlt]
    have run : Run q.w q.s emptyCode r1 m _ 40 := runEmpty hi put_eq
    exact (Run.bind h1 (.yes (h2.lt h3 hlt) (by decide) run)).more (by decide)
  · have run : Run q.w q.s extendCode r1 m _ 60 :=
      runExtend ha hz (by omega) (by simp [r1,hr]) (by simp [r1,ht])
        (by simp [r1,ra]) (by simp [r1,rz]) put_eq h
    exact (Run.bind h1 (.no (h2.ge h3 (by omega)) run)).more (by decide)

theorem runTableRow (ha : a < q.R) (hr : r 4 = q.R) (ht : r 6 = q.T) (ra : r 7 = a)
    (h : Ready q m (a*q.T)) :
    ∃ u, Run q.w q.s (.repeat 8 (reg 6) cellCode) r m u (3+74*q.T) ∧
      Ready q u ((a+1)*q.T) ∧ u 0 = m 0 := by
  rw [Nat.succ_mul a q.T]
  refine Run.loopState (fun z v => Ready q v (a*q.T+z) ∧ v 0 = m 0) 72
    (.regEq ht (q.linear (by have := q.tn; omega))) ⟨h,rfl⟩ ?_ ?_
  · intro j hj v hv
    refine ⟨_, runCell ha hj (by simp [hr]) (by simp [ht]) (by simp [ra]) put_eq hv.1,
      hv.1.next hj, ?_⟩
    simp +decide [emit, hv.2]
  · simp only [E.cost]; omega

theorem runTable (hr : r 4 = q.R) (ht : r 6 = q.T) (m : Heap) :
    ∃ u, Run q.w q.s tableCode r m u (310*q.N) ∧ Table q u ∧ u 0 = m 0 := by
  have h0 : Ready q m (0*q.T) := by
    intro a _ z _ h
    rw [Nat.zero_mul] at h
    omega
  have hR : Eval q.w q.s r m (reg 4) q.R := .regEq hr (q.small q.rn)
  have hh : (reg 4).cost + 2 + 2*q.R + q.R*(3+74*q.T) ≤ 310*q.N := by
    rw [Nat.mul_add, Nat.mul_left_comm q.R 74]
    have := q.table
    have := q.rn
    have := q.npos
    simp only [E.cost]
    omega
  obtain ⟨u,run,h,hu⟩ := Run.loopState (i := 7) (p := .repeat 8 (reg 6) cellCode)
    (fun a v => Ready q v (a*q.T) ∧ v 0 = m 0) (3+74*q.T) hR ⟨h0,rfl⟩
    (fun a ha v hv => by
      obtain ⟨z,g,hz,he⟩ := runTableRow (r := put r 7 a) ha (by simp [hr]) (by simp [ht])
        put_eq hv.1
      exact ⟨z,g,hz,he.trans hv.2⟩) hh
  refine ⟨u,run,?_,hu⟩
  intro a ha z hz
  have h1 := Nat.mul_le_mul_right q.T ha
  rw [Nat.succ_mul] at h1
  exact h a ha z hz (by omega)

end Inv.RAM
