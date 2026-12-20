module

public import DynamicLIS.RamOnline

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

/-- Append one all-zero pair to a fresh bank. -/
def Blank.grow (P : Blank K) : Blank K :=
  ⟨⟨P.mem.cells.push nullCell,0,Nat.zero_le _⟩,by
    simp only [Buffer.view,Region.fresh,Heap.mk.injEq,true_and]
    funext j
    simp only [Buffer.read,Array.getElem?_push]
    split
    · rfl
    · exact congrArg (fun h => h.read j) P.empty⟩

theorem Blank.grow_allocate (i : Nat) :
    (Blank.allocate (K:=K) i).grow=Blank.allocate (i+1) := by
  simp only [grow,allocate,Buffer.zero,Array.replicate_succ]

/-- Prior to interpreting the program, compute the required bank size
and initialize two consecutive cell ranges, one slot in each per step. -/
inductive Device (K : Type) where
  | plan (n : Nat) (input : List K) (power bits : Nat)
  | fill (n : Nat) (input : List K) (todo : Nat) (P Q : Blank K)
  | active (s : Stage K)

def cold (n : Nat) (ws : List K) := Device.plan n ws 1 0
def request (D : Storage K) (ed : Edit K) := Device.active (.beginEdit D ed)
def reply (D : Storage K) := Device.active (answer D)

def Device.complete : Device K → Bool
  | .active (.done ..) => true
  | _ => false

def Device.step : Device K → Device K
  | .plan n xs p k =>
    if p≤n+1 then .plan n xs (p+p) (k+1)
    else .fill n xs (80000000000*(k*k)*(n+1)) (.allocate 0) (.allocate 0)
  | .fill n xs 0 P Q => .active (.choose n 1 xs P Q)
  | .fill n xs (t+1) P Q => .fill n xs t P.grow Q.grow
  | .active s => .active (tick s)

def Device.exec (v : Device K) : Nat → Device K
  | 0 => v
  | t+1 => v.step.exec t

theorem Device.exec_add (v : Device K) (t u : Nat) :
    v.exec (t+u)=(v.exec t).exec u := by
  induction t generalizing v with
  | zero => rw [Nat.zero_add];rfl
  | succ t ih => simp only [Nat.succ_add,exec,ih]

theorem Device.active_exec (s : Stage K) (t : Nat) :
    (Device.active s).exec t=.active (after s t) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih => rw [exec,step,ih,after]

theorem Device.active_complete (s : Stage K) :
    (Device.active s).complete=s.view.complete := by cases s <;> rfl

def Ready (n b : Nat) : Device K → Prop
  | .plan m xs p k => m=n ∧ xs.length≤n ∧ p≤2*(n+1) ∧ k≤logFactor n
  | .fill m xs t P Q => m=n ∧ xs.length≤n ∧ t+P.mem.cells.size=arena n ∧ t+Q.mem.cells.size=arena n
  | .active s => Valid (arena n) n b s

def Device.words : Device K → Nat
  | .plan _ xs _ _ => 48+xs.length+(romCost program)
  | .fill _ xs _ P Q => 48+xs.length+2*P.mem.cells.size+2*Q.mem.cells.size+(romCost program)
  | .active s => s.footprint

theorem room_min (n : Nat) : 48+2*(n+1)≤arena n := by
  have := scale_min n
  unfold arena
  omega

theorem Ready.peak {v : Device K} (h : Ready n b v) : v.words≤peakWords n := by
  have := room_min n
  cases v with
  | plan | fill =>
    simp only [Ready] at h
    simp only [Device.words,peakWords]
    omega
  | active => exact Valid.peak h

end DynamicLIS.Square.RAM
