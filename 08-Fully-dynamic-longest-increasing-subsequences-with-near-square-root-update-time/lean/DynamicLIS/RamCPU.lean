module

public import DynamicLIS.RamBank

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

structure CPU (K : Type) where
  mem : Buffer K
  stack : List (Cont K)
  ctrl : Control K

def CPU.view (s : CPU K) : Machine.State K := ⟨s.mem.view,s.stack,s.ctrl⟩

def Bank.launch (R : Bank K) (a : Code) : CPU K := ⟨R.mem,[],.run .zero a R.root⟩

def CPU.returned (s : CPU K) : Bank K :=
  match s.ctrl with
  | .ret p => ⟨s.mem,p⟩
  | _ => ⟨s.mem,.num 0⟩

theorem Bank.view_launch (R : Bank K) (a : Code) :
    (R.launch a).view=R.view.launch a := rfl

theorem CPU.view_returned (s : CPU K) :
    s.returned.view=Dual.returned s.view := by
  cases s with
  | mk B l c => cases c <;> rfl

variable [LT K] [DecidableLT K]

/-- A read-only ROM, a pair array, a stack, and a fixed control word tuple. -/
def CPU.step : CPU K → CPU K
  | ⟨B,l,.run _ (.op o) x⟩ => ⟨B,l,.ret (o.register B.view x)⟩
  | ⟨B,l,.run s (.thenDo a b) x⟩ => ⟨B,.next s b::l,.run s a x⟩
  | ⟨B,l,.run s (.pair a b) x⟩ => ⟨B,.right s b x::l,.run s a x⟩
  | ⟨B,l,.run s (.branch a b c) x⟩ => ⟨B,.branch s b c x::l,.run s a x⟩
  | ⟨B,l,.run _ (.fix a) x⟩ => ⟨B,l,.run a a x⟩
  | ⟨B,l,.run s .again x⟩ => ⟨B,l,.run s s x⟩
  | ⟨B,.next s a::l,.ret x⟩ => ⟨B,l,.run s a x⟩
  | ⟨B,.right s a y::l,.ret x⟩ => ⟨B,.collect x::l,.run s a y⟩
  | ⟨B,.collect y::l,.ret x⟩ => ⟨B.push y x,l,.ret (.ptr B.used)⟩
  | ⟨B,.branch s a b y::l,.ret x⟩ => ⟨B,l,.run s (if x.truth then a else b) y⟩
  | ⟨B,[],.ret x⟩ => ⟨B,[],.ret x⟩

theorem CPU.view_step (s : CPU K) : s.step.view=Machine.step s.view := by
  rcases s with ⟨B,l,c⟩
  cases c with
  | run _ a _ => cases a <;> simp only [step,view,Machine.step]
  | ret x =>
    cases l with
    | nil => rfl
    | cons f l =>
      cases f <;> try rfl
      simp only [step,view,Machine.step,Buffer.view_push]
      rfl

theorem CPU.mem_step (s : CPU K) :
    s.step.mem=s.mem ∨ ∃ r w,s.step.mem=s.mem.push r w := by
  rcases s with ⟨B,l,c⟩
  cases c with
  | run _ a _ => cases a <;> left <;> simp only [step]
  | ret x =>
    cases l with
    | nil => exact .inl rfl
    | cons f l =>
      cases f <;> first | exact .inl rfl | exact .inr ⟨_,_,rfl⟩

end DynamicLIS.Square.RAM
