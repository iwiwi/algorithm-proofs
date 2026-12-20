module

public import DynamicLIS.RamReads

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

/-- In the setup loop the next zero pair goes at the first unused
index of each range. After setup both arrays have fixed length.
All program reads are in the active prefix and all writes fit. -/
def Permitted (n : Nat) : Device K → Prop
  | .plan .. | .fill _ _ 0 _ _ => True
  | .fill _ _ (_+1) P Q => P.mem.cells.size<arena n ∧ Q.mem.cells.size<arena n
  | .active s => Readable s ∧ Writable s ∧ s.slots=2*arena n

theorem Ready.access (h : Ready n b v) (h' : Ready n b v.step) : Permitted n v := by
  cases v with
  | plan => trivial
  | fill m xs t P Q =>
    cases t with
    | zero => trivial
    | succ t =>
      simp only [Ready] at h
      exact ⟨by omega,by omega⟩
  | active s =>
    change Valid (arena n) n b s at h
    change Valid (arena n) n b (tick s) at h'
    exact ⟨h.readable,may_write h.reserved h'.activeSpace,h.fixed⟩

theorem permitted_all (he : v.exec t=reply D)
    (hs : ∀ i,i≤t → Ready n b (v.exec i) ∧ (v.exec i).words≤peakWords n) (hi : i≤t) :
    Permitted n (v.exec i) := by
  apply (hs i hi).1.access
  rcases Nat.eq_or_lt_of_le hi with heq|hl
  · rw [heq,he]
    have hd := (hs t (Nat.le_refl t)).1
    rw [he] at hd
    exact hd
  have h := (hs (i+1) hl).1
  rw [Device.exec_add] at h
  exact h

theorem Finishes.access (h : Finishes n b v u D) :
    ∃ t,t≤u ∧ Trail n b v t (reply D) ∧
      ∀ i,i≤t → Ready n b (v.exec i) ∧ Permitted n (v.exec i) ∧ (v.exec i).words≤peakWords n := by
  obtain ⟨t,ht,hj,hs⟩ := h.steps
  exact ⟨t,ht,hj,fun i hi => ⟨(hs i hi).1,permitted_all hj.reaches hs hi,(hs i hi).2⟩⟩

end DynamicLIS.Square.RAM
