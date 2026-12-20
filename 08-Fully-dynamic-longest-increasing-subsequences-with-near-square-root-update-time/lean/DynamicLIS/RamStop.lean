module

public import DynamicLIS.RamRates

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

/-- Fuel is an external bound used to observe the run. The transition
does not consult it. A completion check looks only at the control tag. -/
def Device.drive (v : Device K) : Nat → Device K
  | 0 => v
  | t+1 => if v.complete then v else v.step.drive t

theorem Trail.drop (h : Trail n b v (t+1) v') : Trail n b v.step t v' :=
  ⟨h.reaches,fun i hi => h.before (i+1) (by omega)⟩

theorem Trail.stops (h : Trail n b v t (reply D)) (hu : t≤u) :
    v.drive u=reply D := by
  induction t generalizing v u with
  | zero =>
    have he : v=reply D := h.reaches
    subst v
    cases u with
    | zero => rfl
    | succ u => rw [Device.drive,ite_eq_left (show (reply D).complete=true from rfl)]
  | succ t ih =>
    cases u with
    | zero => omega
    | succ u =>
      have ha : v.complete=false := (h.before 0 (by omega)).1
      rw [Device.drive,ha,ite_eq_right Bool.false_ne_true]
      exact ih h.drop (by omega)

theorem Trail.unique (h : Trail n b v t (reply D)) (g : Trail n b v u (reply E)) :
    t=u ∧ D=E := by
  have he : t=u := by
    rcases Nat.lt_trichotomy t u with hl|hl|hl
    · have := (g.before t hl).1
      rw [h.reaches] at this
      cases this
    · exact hl
    have := (h.before u hl).1
    rw [g.reaches] at this
    cases this
  subst u
  have hf := Device.active.inj (h.reaches.symm.trans g.reaches)
  exact ⟨rfl,(Stage.done.inj hf).1⟩

/-- Time counts every transition, including the final report. -/
structure Finishes (n b : Nat) (v : Device K) (budget : Nat) (D : Storage K) : Prop where
  steps : ∃ t,t≤budget ∧ Trail n b v t (reply D) ∧
    ∀ i,i≤t → Ready n b (v.exec i) ∧ (v.exec i).words≤peakWords n

theorem Trail.within (hj : Trail n b v t (reply D)) (ht : t≤u)
    (hr : Ready n b (reply D)) : Finishes n b v u D := by
  refine ⟨t,ht,hj,?_⟩
  intro i hi
  have h : Ready n b (v.exec i) := by
    rcases Nat.eq_or_lt_of_le hi with rfl|hl
    · rw [hj.reaches];exact hr
    exact (hj.before i hl).2
  exact ⟨h,h.peak⟩

theorem Finishes.output (h : Finishes n b v t D) (ht : t≤u) : v.drive u=reply D := by
  obtain ⟨_,ha,hj,_⟩ := h.steps
  exact hj.stops (Nat.le_trans ha ht)

theorem Finishes.unique (h : Finishes n b v t D) (g : Finishes n b v u E) : D=E := by
  obtain ⟨_,_,hj,_⟩ := h.steps
  obtain ⟨_,_,hg,_⟩ := g.steps
  exact (hj.unique hg).2

end DynamicLIS.Square.RAM
