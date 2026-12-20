module

public import DynamicLIS.MachineHeap

@[expose] public section

/-! Single-instruction, interruptible execution. Procedure and child
code identifiers refer to a fixed finite program. A pending activation
uses a tag, at most three code identifiers and at most one register. -/
set_option autoImplicit false
namespace DynamicLIS.Machine

inductive Cont (K : Type) where
  | next : Code → Code → Cont K
  | right : Code → Code → Ref K → Cont K
  | collect : Ref K → Cont K
  | branch : Code → Code → Code → Ref K → Cont K

inductive Control (K : Type) where
  | run : Code → Code → Ref K → Control K
  | ret : Ref K → Control K

structure State (K : Type) where
  mem : Heap K
  stack : List (Cont K)
  ctrl : Control K

variable {K : Type}

def State.space (s : State K) := 2*s.mem.used+5*s.stack.length+6

def State.done (s : State K) : Bool :=
  match s.ctrl,s.stack with
  | .ret _,[] => true
  | _,_ => false

variable [LT K] [DecidableLT K]

def step : State K → State K
  | ⟨h,l,.run _ (.op o) x⟩ => ⟨h,l,.ret (o.register h x)⟩
  | ⟨h,l,.run s (.thenDo a b) x⟩ => ⟨h,.next s b::l,.run s a x⟩
  | ⟨h,l,.run s (.pair a b) x⟩ => ⟨h,.right s b x::l,.run s a x⟩
  | ⟨h,l,.run s (.branch a b c) x⟩ => ⟨h,.branch s b c x::l,.run s a x⟩
  | ⟨h,l,.run _ (.fix a) x⟩ => ⟨h,l,.run a a x⟩
  | ⟨h,l,.run s .again x⟩ => ⟨h,l,.run s s x⟩
  | ⟨h,.next s a::l,.ret x⟩ => ⟨h,l,.run s a x⟩
  | ⟨h,.right s a y::l,.ret x⟩ => ⟨h,.collect x::l,.run s a y⟩
  | ⟨h,.collect y::l,.ret x⟩ => ⟨h.push y x,l,.ret (.ptr h.used)⟩
  | ⟨h,.branch s b c y::l,.ret x⟩ => ⟨h,l,.run s (if x.truth then b else c) y⟩
  | ⟨h,[],.ret x⟩ => ⟨h,[],.ret x⟩

def advance (s : State K) : Nat → State K
  | 0 => s
  | n+1 => advance (step s) n

theorem advance_add (s : State K) (n m : Nat) :
    advance s (n+m)=advance (advance s n) m := by
  induction n generalizing s with
  | zero => rw [Nat.zero_add];rfl
  | succ n ih => simp only [Nat.succ_add,advance,ih]

theorem step_bound (s : State K) :
    Keeps s.mem (step s).mem ∧ (step s).mem.used≤s.mem.used+1 ∧
    (step s).space≤s.space+5 := by
  rcases s with ⟨h,l,c⟩
  cases c with
  | run self a x =>
    cases a <;> simp only [step,State.space,List.length_cons] <;>
      exact ⟨Keeps.refl _,by omega,by omega⟩
  | ret x =>
    cases l with
    | nil => exact ⟨Keeps.refl _,Nat.le_succ _,Nat.le_add_right _ _⟩
    | cons k l =>
      cases k <;> simp only [step,State.space,List.length_cons]
      all_goals
        first
        | exact ⟨Keeps.refl _,by omega,by omega⟩
        | exact ⟨h.keeps _ _,Nat.le_refl _,by simp only [Heap.push];omega⟩

theorem advance_bound (s : State K) (n : Nat) :
    Keeps s.mem (advance s n).mem ∧ (advance s n).mem.used≤s.mem.used+n ∧
    (advance s n).space≤s.space+5*n := by
  induction n generalizing s with
  | zero => exact ⟨Keeps.refl _,Nat.le_refl _,Nat.le_refl _⟩
  | succ n ih =>
    rw [advance]
    obtain ⟨hm,hn,hb⟩ := ih (step s)
    obtain ⟨hh,h₁,h₂⟩ := step_bound s
    exact ⟨hh.trans hm,by omega,by omega⟩

theorem halted {s : State K} (h : s.done=true) (n : Nat) : advance s n=s := by
  rcases s with ⟨h',l,c⟩
  cases c <;> cases l <;> simp [State.done] at h
  induction n with
  | zero => rfl
  | succ n ih => rw [advance,step,ih]

end DynamicLIS.Machine
