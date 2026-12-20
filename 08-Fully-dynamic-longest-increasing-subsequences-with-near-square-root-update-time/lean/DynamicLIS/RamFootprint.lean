module

public import DynamicLIS.RamCapacity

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

def romCost (P : List Code) := 4*P.length

/-- Both arrays count in full throughout, including unused tails.
Adding the earlier active footprint deliberately counts the active
heap pairs twice, so that stacks and scratch remain covered. -/
def Stage.slots : Stage K → Nat
  | .choose _ _ _ P Q => P.mem.cells.size+Q.mem.cells.size
  | .load _ _ R Q => R.mem.cells.size+Q.mem.cells.size
  | .beginEdit D _ | .done D _ => D.live.mem.cells.size+D.shadow.mem.cells.size
  | .run mode s => s.mem.cells.size+mode.other.cells.size
  | .transfer R S _ _ _ _ => R.mem.cells.size+S.mem.cells.size

def Stage.footprint (s : Stage K) := s.view.space+2*s.slots+(romCost program)

def peakWords (n : Nat) := 5*arena n + (romCost program)

theorem Reserved.slots (h : Reserved lo hi s) : 2*lo≤s.slots ∧ s.slots≤2*hi := by
  cases s <;> simp only [Reserved,Stage.slots,Band] at h ⊢ <;> constructor <;> omega

structure Valid (lo n b : Nat) (s : Stage K) : Prop where
  reserved : Reserved lo (arena n) s
  safe : s.view.safe (limit b)
  activeSpace : s.view.space≤arena n

theorem Valid.peak (hv : Valid lo n b s) : s.footprint≤peakWords n := by
  have h := hv.reserved.slots.2
  have h' := hv.activeSpace
  exact Nat.add_le_add_right (by omega) _

theorem Valid.fixed (hv : Valid (arena n) n b s) : s.slots=2*arena n :=
  Nat.le_antisymm hv.reserved.slots.2 hv.reserved.slots.1

/-- First return, including the answer, under the actual transition.
The whole interval, including the final state, satisfies the bounds. -/
structure Run (lo n b : Nat) (s : Stage K) (t : Nat) (D : Storage K) : Prop where
  result : after s t=answer D
  first : ∀ i,i<t → (after s i).view.complete=false
  valid : ∀ i,i≤t → Valid lo n b (after s i)

theorem refine_session {F : Store K} (hr : Session n b s.view t F)
    (hs : Reserved lo (arena n) s) :
    ∃ D,Run lo n b s t D ∧ D.view=F := by
  obtain ⟨D,hd,hf⟩ := done_view ((view_after s t).trans hr.path.finish)
  have hp : ∀ i,i≤t → (after s i).view.space≤arena n := by
    intro i hi
    rw [view_after]
    exact hr.space i hi
  refine ⟨D,⟨hd,?_,?_⟩,hf⟩
  · intro i hi
    rw [view_after]
    exact (hr.path.before i hi).1
  intro i hi
  refine ⟨hs.after hp hi,?_,hp i hi⟩
  rw [view_after]
  exact hr.safe i hi

theorem Run.end_valid (hr : Run lo n b s t D) : Valid lo n b (answer D) := by
  rw [←hr.result]
  exact hr.valid t (Nat.le_refl _)

end DynamicLIS.Square.RAM
