module

public import DynamicLIS.RamRefine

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

/-- Bounds on allocated array lengths, even for retired slots. -/
def Band (lo hi : Nat) (B : Buffer K) := lo≤B.cells.size ∧ B.cells.size≤hi

def Frame.other : Frame K → Buffer K
  | .boot Q => Q.mem
  | .front _ R | .serve R | .extend R _ => R.mem

def Reserved (lo hi : Nat) : Stage K → Prop
  | .choose _ _ _ P Q => Band lo hi P.mem ∧ Band lo hi Q.mem
  | .load _ _ R Q => Band lo hi R.mem ∧ Band lo hi Q.mem
  | .beginEdit D _ | .done D _ => Band lo hi D.live.mem ∧ Band lo hi D.shadow.mem
  | .run mode s => Band lo hi s.mem ∧ Band lo hi mode.other
  | .transfer R S _ _ _ _ => Band lo hi R.mem ∧ Band lo hi S.mem

theorem Band.push (h : Band lo hi B) (h' : B.used+1≤hi) :
    Band lo hi (B.push r w) := by
  unfold Band at *
  rw [(B.writes r w).2]
  omega

theorem Band.advance (h : Band lo hi cpu.mem) (h' : cpu.step.mem.used≤hi) :
    Band lo hi cpu.step.mem := by
  rcases cpu.mem_step with he|⟨r,w,he⟩
  · rw [he];exact h
  rw [he,(Buffer.writes _ _ _).1] at h'
  rw [he]
  exact h.push h'

theorem Bank.edit_size (R : Bank K) (ed : Edit K) :
    (R.withEdit ed).mem.used=R.mem.used+3 ∧
    (R.withEdit ed).mem.cells.size=max R.mem.cells.size (R.mem.used+3) := by
  simp only [withEdit,cons,(Buffer.writes _ _ _).1,(Buffer.writes _ _ _).2]
  exact ⟨trivial,by omega⟩

theorem Bank.packet_size (R : Bank K) (f r w : Ref K) :
    (R.withPacket f r w).mem.used=R.mem.used+3 ∧
    (R.withPacket f r w).mem.cells.size=max R.mem.cells.size (R.mem.used+3) := by
  simp only [withPacket,cons,(Buffer.writes _ _ _).1,(Buffer.writes _ _ _).2]
  exact ⟨trivial,by omega⟩

theorem Band.edit (h : Band lo hi R.mem) (h' : R.mem.used+3≤hi) :
    Band lo hi (R.withEdit ed).mem := by
  unfold Band at *
  rw [(R.edit_size ed).2]
  omega

theorem Band.packet (h : Band lo hi R.mem) (h' : R.mem.used+3≤hi) :
    Band lo hi (R.withPacket f r w).mem := by
  unfold Band at *
  rw [(R.packet_size f r w).2]
  omega

theorem Band.finish (h : Band lo hi R.mem) (h' : Band lo hi mode.other)
    (hp : (mode.finish R).view.space≤hi) :
    Reserved lo hi (mode.finish R) := by
  cases mode with
  | boot => exact ⟨h,h'⟩
  | serve => exact ⟨h,h'⟩
  | extend S last =>
    cases last
    · exact ⟨h',h⟩
    exact ⟨h,h'⟩
  | front ed S =>
    change Band lo hi S.mem at h'
    simp only [Frame.finish,Stage.view,Phase.space,CPU.view,State.space,Bank.launch,
      Buffer.view,(Bank.edit_size _ _).1,Bank.cons,(Buffer.writes _ _ _).1] at hp
    have he : S.mem.used+4≤hi := by omega
    refine ⟨?_,h⟩
    apply Band.edit (R:=S.cons R.fst.root) (h'.push (by omega))
    simp only [Bank.cons,(Buffer.writes _ _ _).1];exact he

end DynamicLIS.Square.RAM
