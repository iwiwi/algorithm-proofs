module

public import DynamicLIS.RamLower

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

variable {code : Layout} {unit : Processor K} {P : List Code} {C : Nat}

/-- Both arrays count in full, including the unused portions. The
input and stack count at their current lengths. Six additional words
cover the local processor control, and the controller has 48 words. -/
def Engine.dataWords (s : Engine K) : Nat :=
  48 + match s with
  | .plan _ xs _ _ => xs.length
  | .fill _ xs _ U V | .choose _ _ xs U V =>
    xs.length+2*(U.mem.cells.size+V.mem.cells.size)
  | .load _ xs R Q => xs.length+2*(R.mem.cells.size+Q.mem.cells.size)
  | .beginEdit D _ | .done D _ =>
    2*(D.live.mem.cells.size+D.shadow.mem.cells.size)
  | .run mode cpu =>
    2*(cpu.mem.cells.size+mode.other.cells.size)+5*cpu.stack.length+6
  | .transfer R S _ _ _ _ => 2*(R.mem.cells.size+S.mem.cells.size)

def Engine.words (k : Layout) (s : Engine K) := s.dataWords+4*k.rom.size

def Device.budget : Device K → Nat
  | .plan _ xs _ _ => 48+xs.length
  | .fill _ xs _ U V => 48+xs.length+2*U.mem.cells.size+2*V.mem.cells.size
  | .active s => s.view.space+2*s.slots

theorem Device.words_eq (v : Device K) : v.words=v.budget+romCost program := by
  cases v <;> rfl

theorem Stage.lower_space (s : Stage K) (P : List Code) :
    (s.lower P).dataWords≤s.view.space+2*s.slots := by
  cases s <;>
    simp only [lower,Engine.dataWords,view,Phase.space,slots,CPU.numeric,
      List.length_map,CPU.view,State.space] <;> omega

theorem Device.lower_words (v : Device K) (P : List Code) :
    (v.lower P).words (link P)≤v.budget+romCost P := by
  unfold Engine.words
  simp only [link,assemble_size]
  apply Nat.add_le_add_right
  cases v with
  | plan => exact Nat.le_refl _
  | fill => simp only [lower,Engine.dataWords,budget];omega
  | active s => exact s.lower_space P

theorem Device.lower_peak (v : Device K) : (v.lower program).words (link program)≤v.words := by
  rw [v.words_eq]
  exact v.lower_words program

def Engine.control (k : Layout) (W : Nat) : Engine K → Prop
  | .run _ cpu => cpu.valid W k.rom.size
  | _ => True

theorem Ready.lower_control (hr : Ready n b v) :
    (v.lower program).control (link program) (limit b) := by
  cases v with
  | plan | fill => trivial
  | active s =>
    cases s with
    | run mode cpu =>
      change (cpu.numeric program).valid (limit b) (assemble program).size
      rw [assemble_size]
      exact hr.numeric.1
    | _ => trivial

end DynamicLIS.Square.RAM
