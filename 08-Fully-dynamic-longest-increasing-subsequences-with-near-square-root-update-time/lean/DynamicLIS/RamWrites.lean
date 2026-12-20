module

public import DynamicLIS.RamCompact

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

/-- A request for k adjacent two-word writes, beginning at used.
A bound of zero does not authorize any write. -/
def Room (B : Buffer K) (k : Nat) := B.used+k≤B.cells.size

theorem room_zero (B : Buffer K) : Room B 0 := B.cut

theorem Room.write (h : Room B (k+1)) (r w : Ref K) :
    (∃ i : B.used<B.cells.size,(B.push r w).cells=B.cells.set B.used (r,w) i) ∧
      Room (B.push r w) k := by
  unfold Room at h ⊢
  have hs := B.writes r w
  exact ⟨B.fixed r w (by omega),by omega⟩

def CPU.writes (cpu : CPU K) :=
  match cpu.ctrl,cpu.stack with
  | .ret _,.collect _::_ => 1
  | _,_ => 0

theorem CPU.used_step (s : CPU K) : s.step.mem.used=s.mem.used+s.writes := by
  rcases s with ⟨B,l,c⟩
  cases c with
  | run _ a _ =>
    cases a <;> simp only [step,writes,Nat.add_zero]
  | ret x =>
    cases l with
    | nil => rfl
    | cons f l =>
      cases f <;> first | rfl | exact (Buffer.writes _ _ _).1

def Frame.writable : Frame K → Prop
  | .front _ live => Room live.mem 4
  | _ => True

def Writable : Stage K → Prop
  | .choose .. | .done .. => True
  | .load _ _ R _ => Room R.mem 1
  | .beginEdit D _ => Room D.shadow.mem 3
  | .run mode cpu =>
    if cpu.view.done then mode.writable else Room cpu.mem cpu.writes
  | .transfer _ S _ _ src _ => Room S.mem (match src with | .ptr _ => 1 | _ => 3)

theorem Frame.may_write (hr : Band hi hi mode.other)
    (hs : (mode.finish R).view.space≤hi) : mode.writable := by
  cases mode with
  | front ed S =>
    change Band hi hi S.mem at hr
    simp only [finish,Stage.view,Phase.space,CPU.view,State.space,Bank.launch,
      Buffer.view,(Bank.edit_size _ _).1,Bank.cons,(Buffer.writes _ _ _).1] at hs
    change S.mem.used+4≤S.mem.cells.size
    exact Nat.le_trans (by omega) hr.1
  | _ => trivial

theorem may_write (hr : Reserved hi hi s) (hs : (tick s).view.space≤hi) : Writable s := by
  cases s with
  | choose | done => trivial
  | load b xs R Q =>
    change R.mem.used+1≤R.mem.cells.size
    apply Nat.le_trans _ hr.1.1
    cases xs <;> simp only [tick,Stage.view,Phase.space,CPU.view,State.space,Bank.view,
      Bank.launch,Buffer.view,Bank.cons,(Buffer.writes _ _ _).1] at hs <;> omega
  | beginEdit D ed =>
    change D.shadow.mem.used+3≤D.shadow.mem.cells.size
    apply Nat.le_trans _ hr.2.1
    simp only [tick,Stage.view,Phase.space,CPU.view,State.space,Bank.launch,
      Buffer.view,(Bank.edit_size _ _).1] at hs
    omega
  | run mode s =>
    rw [tick] at hs
    rw [Writable]
    split
    · rename_i h
      rw [ite_eq_left h] at hs
      exact Frame.may_write hr.2 hs
    · rename_i h
      rw [ite_eq_right h] at hs
      apply Nat.le_trans _ hr.1.1
      simp only [Stage.view,Phase.space,CPU.view,State.space,Buffer.view,CPU.used_step] at hs
      omega
  | transfer R S last b src acc =>
    unfold Writable Room
    apply Nat.le_trans _ hr.2.1
    cases src <;> simp only [tick,Stage.view,Phase.space,CPU.view,State.space,Bank.view,
      Bank.launch,Buffer.view,(Bank.packet_size _ _ _ _).1,(Buffer.writes _ _ _).1] at hs ⊢ <;> omega

end DynamicLIS.Square.RAM
