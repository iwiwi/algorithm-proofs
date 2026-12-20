module

public import DynamicLIS.RamNumeric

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

/-- A fixed table of instructions and the five entry literals.
Literals are part of the constant controller reserve. -/
structure Layout where
  rom : Array Instruction
  zero : Nat
  boot : Nat
  front : Nat
  serve : Nat
  extend : Nat

def link (P : List Code) : Layout :=
  ⟨assemble P,addr P .zero,addr P bootstrap,addr P advanceCopy,addr P liveCode,addr P backupCode⟩

def Layout.valid (k : Layout) : Prop :=
  k.zero<k.rom.size ∧ k.boot<k.rom.size ∧ k.front<k.rom.size ∧
    k.serve<k.rom.size ∧ k.extend<k.rom.size ∧
    ∀ i,i<k.rom.size → ∃ op,k.rom[i]?=some op ∧ op.fits k.rom.size

theorem link_valid : (link program).valid := by
  obtain ⟨hz,hb,hf,hs,he⟩ := program_ok
  simp only [Layout.valid,link,assemble_size]
  exact ⟨address_lt hz,address_lt hb,address_lt hf,address_lt hs,address_lt he,rom_ok.2⟩

def Layout.enter (k : Layout) (pc : Nat) (R : Bank K) : Processor K :=
  ⟨R.mem,[],.run k.zero pc R.root⟩

theorem enter_link (R : Bank K) (a : Code) (P : List Code) :
    (link P).enter (addr P a) R=(R.launch a).numeric P := rfl

def Processor.halted (s : Processor K) : Bool :=
  match s.ctrl,s.stack with
  | .ret _,[] => true
  | _,_ => false

def Processor.returned (s : Processor K) : Bank K :=
  match s.ctrl with
  | .ret r => ⟨s.mem,r⟩
  | _ => ⟨s.mem,.num 0⟩

theorem CPU.halt_iff (s : CPU K) (P : List Code) :
    (s.numeric P).halted=s.view.done := by
  rcases s with ⟨B,l,c⟩
  cases c <;> cases l <;> rfl

theorem CPU.return_same (s : CPU K) (P : List Code) :
    (s.numeric P).returned=s.returned := by
  rcases s with ⟨B,l,c⟩
  cases c <;> rfl

end DynamicLIS.Square.RAM
