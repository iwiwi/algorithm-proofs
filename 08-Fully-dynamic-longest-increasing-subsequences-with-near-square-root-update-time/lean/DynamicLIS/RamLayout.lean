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

def link (P : List Code) : Layout :=
  ⟨assemble P,addr P .zero,addr P bootstrap,addr P advanceCopy,addr P liveCode,addr P backupCode⟩

theorem link_valid : (link program).valid := by
  obtain ⟨hz,hb,hf,hs,he⟩ := program_ok
  simp only [Layout.valid,link,assemble_size]
  exact ⟨address_lt hz,address_lt hb,address_lt hf,address_lt hs,address_lt he,rom_ok.2⟩

theorem enter_link (R : Bank K) (a : Code) (P : List Code) :
    (link P).enter (addr P a) R=(R.launch a).numeric P := rfl

theorem CPU.halt_iff (s : CPU K) (P : List Code) :
    (s.numeric P).halted=s.view.done := by
  rcases s with ⟨B,l,c⟩
  cases c <;> cases l <;> rfl

theorem CPU.return_same (s : CPU K) (P : List Code) :
    (s.numeric P).returned=s.returned := by
  rcases s with ⟨B,l,c⟩
  cases c <;> rfl

end DynamicLIS.Square.RAM
