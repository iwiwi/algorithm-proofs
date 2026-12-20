module

public import DynamicLIS.RamBoot

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace DynamicLIS.Square.RAM
open Machine Dual

variable {K : Type} {x y z : Value K} {a c : Code}
  {i j k m n W t u b lo hi : Nat} {ed : Edit K} {ws xs ys : List K} {A : K}
  {f d r w : Ref K} {last : Bool}

variable {B B' : Buffer K}

variable {R S T : Bank K} {D E : Storage K}

variable [LT K] [DecidableLT K] {cpu : CPU K}

variable {s s' : Stage K} {mode : Frame K}

variable {v v' v'' : Device K}

structure Trail (n b : Nat) (v : Device K) (t : Nat) (v' : Device K) : Prop where
  reaches : v.exec t=v'
  before : ∀ i,i<t → (v.exec i).complete=false ∧ Ready n b (v.exec i)

theorem Trail.one (ha : v.complete=false) (hr : Ready n b v) : Trail n b v 1 v.step := by
  refine ⟨rfl,?_⟩
  intro i hi
  rw [show i=0 by omega]
  exact ⟨ha,hr⟩

theorem Trail.enter (ha : v.complete=false) (hr : Ready n b v)
    (hj : Trail n b v.step t v') : Trail n b v (t+1) v' := by
  refine ⟨hj.reaches,?_⟩
  intro i hi
  cases i with
  | zero => exact ⟨ha,hr⟩
  | succ => exact hj.before _ (by omega)

theorem Trail.comp (ha : Trail n b v t v') (hb : Trail n b v' u v'') :
    Trail n b v (t+u) v'' := by
  refine ⟨by rw [Device.exec_add,ha.reaches,hb.reaches],?_⟩
  intro i hi
  by_cases hl : i<t
  · exact ha.before i hl
  rw [show i=t+(i-t) by omega,Device.exec_add,ha.reaches]
  exact hb.before _ (by omega)

theorem Run.trail (hr : Run (arena n) n b s t D) :
    Trail n b (.active s) t (reply D) := by
  refine ⟨by rw [Device.active_exec,hr.result];rfl,?_⟩
  intro i hi
  rw [Device.active_exec,Device.active_complete]
  exact ⟨hr.first i hi,hr.valid i (by omega)⟩

theorem fill_cells (hw : ws.length≤n) (ht : t+i=arena n) :
    Trail n b (.fill n ws t (.allocate i) (.allocate i)) (t+1)
      (.active (start n (arena n) ws)) := by
  have h : Ready n b (.fill n ws t (.allocate i) (.allocate i)) := by
    simp [Ready,hw,Blank.allocate,Buffer.zero,ht]
  induction t generalizing i with
  | zero =>
    have : i=arena n := by omega
    subst i
    exact Trail.one rfl h
  | succ t ih =>
    refine Trail.enter rfl h ?_
    rw [Device.step,Blank.grow_allocate]
    apply ih (by omega)
    simp [Ready,hw,Blank.allocate,Buffer.zero]
    omega

theorem log_power (n : Nat) : 2^logFactor n≤2*(n+1) := by
  have := Nat.log2_self_le (Nat.succ_ne_zero n)
  rw [logFactor,Nat.pow_succ,Nat.mul_comm]
  exact Nat.mul_le_mul_left _ this

theorem plan_steps (hw : ws.length≤n) (ht : i+t=logFactor n) :
    Trail n b (.plan n ws (2^i) i) (t+1)
      (.fill n ws (arena n) (.allocate 0) (.allocate 0)) := by
  induction t generalizing i with
  | zero =>
    rw [Nat.add_zero] at ht
    subst i
    have hr : Ready n b (.plan n ws (2^logFactor n) (logFactor n)) :=
      ⟨rfl,hw,log_power n,Nat.le_refl _⟩
    have h := Trail.one rfl hr
    have hp : n+1<2^logFactor n := Nat.lt_log2_self
    rw [Device.step,ite_eq_right (by omega),Nat.mul_assoc,←Nat.pow_two] at h
    exact h
  | succ t ih =>
    have he : 2^i≤n+1 := by
      have hi : i≤(n+1).log2 := by unfold logFactor at ht;omega
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide) hi) (Nat.log2_self_le (by omega))
    refine Trail.enter rfl ⟨rfl,hw,by omega,by omega⟩ ?_
    rw [Device.step,ite_eq_left he,←Nat.mul_two,←Nat.pow_succ]
    exact ih (by omega)

def startup (n : Nat) := (logFactor n+1)+(arena n+1)

theorem startup_trail (hw : ws.length≤n) :
    Trail n b (cold n ws) (startup n) (.active (start n (arena n) ws)) :=
  (plan_steps (i:=0) (t:=logFactor n) hw (Nat.zero_add _)).comp
    (fill_cells hw (Nat.add_zero _))

end DynamicLIS.Square.RAM
