module

public import DynamicLIS.RamROM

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

variable {P : List Code} {u' v' : Code}

structure Processor (K : Type) where
  mem : Buffer K
  stack : List (Return K)
  ctrl : Register K

def CPU.numeric (P : List Code) (s : CPU K) : Processor K :=
  ⟨s.mem,s.stack.map (place P),number P s.ctrl⟩

def Processor.valid (W n : Nat) (s : Processor K) :=
  Clean W s.mem.view ∧ s.ctrl.bounded W s.mem.used n ∧
    ∀ r∈s.stack,r.bounded W s.mem.used n

def Processor.space (s : Processor K) := 2*s.mem.used+5*s.stack.length+6

theorem CPU.numeric_valid (h : Machine.Valid W P cpu.view) :
    (cpu.numeric P).valid W P.length := by
  refine ⟨h.heap,number_ok h.ctrl,?_⟩
  intro r hr
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hr
  exact place_ok (h.stack f hf)

theorem CPU.numeric_space (s : CPU K) (P : List Code) :
    (s.numeric P).space=s.view.space := by
  simp [numeric,Processor.space,view,State.space,Buffer.view]

def Processor.step (rom : Array Instruction) : Processor K → Processor K
  | ⟨B,l,.run s pc x⟩ =>
    match rom[pc]?.getD .again with
    | .op o => ⟨B,l,.ret (o.register B.view x)⟩
    | .seq a b => ⟨B,.next s b::l,.run s a x⟩
    | .pair a b => ⟨B,.right s b x::l,.run s a x⟩
    | .branch a b c => ⟨B,.branch s b c x::l,.run s a x⟩
    | .fix a => ⟨B,l,.run a a x⟩
    | .again => ⟨B,l,.run s s x⟩
  | ⟨B,.next s a::l,.ret x⟩ => ⟨B,l,.run s a x⟩
  | ⟨B,.right s a y::l,.ret x⟩ => ⟨B,.collect x::l,.run s a y⟩
  | ⟨B,.collect y::l,.ret x⟩ => ⟨B.push y x,l,.ret (.ptr B.used)⟩
  | ⟨B,.branch s a b y::l,.ret x⟩ => ⟨B,l,.run s (if x.truth then a else b) y⟩
  | ⟨B,[],.ret x⟩ => ⟨B,[],.ret x⟩

theorem CPU.numeric_step (h : Machine.Valid W P cpu.view) :
    (cpu.numeric P).step (assemble P) = cpu.step.numeric P := by
  rcases cpu with ⟨B,l,c⟩
  cases c with
  | run s a x =>
    have he : Known P a := h.ctrl.2.1
    simp only [numeric,number,Processor.step,fetch he,Option.getD_some]
    cases a <;> simp only [encode,step,List.map_cons,place]
  | ret x =>
    cases l with
    | nil => rfl
    | cons f l =>
      cases f with
      | branch => cases hx : x.truth <;> simp only [numeric,number,List.map_cons,place,
          Processor.step,step,hx,Bool.false_eq_true,↓reduceIte]
      | _ => rfl

theorem Ready.numeric {mode : Frame K} (h : Ready n b (.active (.run mode cpu))) :
    (cpu.numeric program).valid (limit b) program.length ∧
    (cpu.numeric program).space=cpu.view.space ∧
    (cpu.numeric program).step (assemble program) = cpu.step.numeric program := by
  change Valid _ _ _ (.run mode cpu) at h
  exact ⟨CPU.numeric_valid h.safe.2,cpu.numeric_space _,CPU.numeric_step h.safe.2⟩

end DynamicLIS.Square.RAM
