module

public import DynamicLIS.RamWrites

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

/-- Every directly addressed pair is both live and in the actual array. -/
def InBounds (B : Buffer K) (r : Ref K) :=
  ∀ i,r=.ptr i → i<B.used ∧ i<B.cells.size

theorem in_bounds (h : Sized W B.used r) : InBounds B r := by
  intro i he
  subst r
  exact ⟨h,Nat.lt_of_lt_of_le h B.cut⟩

theorem Bank.access (h : R.view.safe W) : InBounds R.mem R.root :=
  in_bounds (W:=W) h.2

theorem Bank.right (h : R.view.safe W) : R.snd.view.safe W := by
  refine ⟨h.1,?_⟩
  have hr : Sized W R.mem.used R.root := h.2
  change Sized W R.mem.used R.view.read.2
  simp only [Region.read,Bank.view]
  split
  · rename_i i he
    rw [he] at hr
    exact (h.1 i hr).2
  · exact Sized.nat (Nat.zero_le _)

theorem CPU.return_safe (h : Machine.Valid W program cpu.view) :
    cpu.returned.view.safe W := by
  rcases cpu with ⟨B,l,c⟩
  cases c with
  | run => exact ⟨h.heap,Sized.nat (Nat.zero_le _)⟩
  | ret => exact ⟨h.heap,h.ctrl⟩

/-- On a serving return read the output pair, the packet and the
capacity/tape pair. A promotion reads the chosen live header. -/
def Frame.readable (R : Bank K) : Frame K → Prop
  | .boot _ | .front .. => InBounds R.mem R.root
  | .serve _ => InBounds R.mem R.root ∧ InBounds R.snd.mem R.snd.root ∧
      InBounds R.snd.snd.mem R.snd.snd.root
  | .extend S _ => InBounds R.mem R.root ∧ InBounds S.mem S.root

theorem Frame.may_read (h : R.view.safe W) (hm : mode.view.safe W) : mode.readable R := by
  cases mode with
  | boot | front => exact Bank.access h
  | serve =>
    have hs := Bank.right h
    exact ⟨Bank.access h,Bank.access hs,Bank.access (Bank.right hs)⟩
  | extend => exact ⟨Bank.access h,Bank.access hm⟩

def CPU.readable (s : CPU K) :=
  match s.ctrl with
  | .run _ _ p => InBounds s.mem p
  | .ret _ => True

theorem CPU.may_read (h : Machine.Valid W program cpu.view) : cpu.readable := by
  rcases cpu with ⟨B,l,c⟩
  cases c with
  | run => exact in_bounds (W:=W) h.ctrl.2.2
  | ret => trivial

def Readable : Stage K → Prop
  | .run mode cpu => cpu.readable ∧ mode.readable cpu.returned
  | .transfer R _ _ _ src _ => InBounds R.mem src
  | .done D _ => InBounds D.live.mem D.live.root
  | _ => True

theorem Valid.readable (h : Valid lo n b s) : Readable s := by
  have hs := h.safe
  cases s with
  | choose | load | beginEdit => trivial
  | run =>
    exact ⟨CPU.may_read hs.2,Frame.may_read (CPU.return_safe hs.2) hs.1⟩
  | transfer => exact in_bounds (W:=limit b) hs.2.2.2.1
  | done => exact Bank.access (W:=limit b) hs.1

end DynamicLIS.Square.RAM
