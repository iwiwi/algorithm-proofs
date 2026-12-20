module

public import DynamicLIS.RamInstruction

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

theorem program_closed (hc : c∈program) : Known program c := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := program_ok
  simp only [program,List.mem_append] at hc
  rcases hc with (((h|h)|h)|h)|h
  · exact contained h₀ h
  · exact contained h₁ h
  · exact contained h₂ h
  · exact contained h₃ h
  exact contained h₄ h

theorem valid_rom (P : List Code) (h : ∀ c∈P,Known P c) :
    (assemble P).size=P.length ∧
      ∀ i,i<P.length → ∃ ins,(assemble P)[i]?=some ins ∧ ins.fits P.length := by
  refine ⟨assemble_size _,?_⟩
  intro i hi
  have ha := h P[i] (List.getElem_mem hi)
  refine ⟨_,?_,encode_ok ha⟩
  rw [assemble,List.getElem?_toArray,List.getElem?_map,List.getElem?_eq_getElem hi]
  rfl

theorem rom_ok : (assemble program).size=program.length ∧
    ∀ i,i<program.length → ∃ ins,(assemble program)[i]?=some ins ∧ ins.fits program.length :=
  valid_rom _ (fun _ => program_closed)

inductive Return (K : Type) where
  | next (proc pc : Nat)
  | right (proc pc : Nat) (r : Ref K)
  | collect (r : Ref K)
  | branch (proc yes no : Nat) (r : Ref K)

inductive Register (K : Type) where
  | run (proc pc : Nat) (r : Ref K)
  | ret (r : Ref K)

def place (P : List Code) : Cont K → Return K
  | .next proc a => .next (addr P proc) (addr P a)
  | .right proc a x => .right (addr P proc) (addr P a) x
  | .collect x => .collect x
  | .branch proc a b x => .branch (addr P proc) (addr P a) (addr P b) x

def number (P : List Code) : Control K → Register K
  | .run proc a x => .run (addr P proc) (addr P a) x
  | .ret x => .ret x

def Return.bounded (W m n : Nat) : Return K → Prop
  | .next i j => i<n ∧ j<n
  | .right i j x => i<n ∧ j<n ∧ Sized W m x
  | .collect x => Sized W m x
  | .branch i j k x => i<n ∧ j<n ∧ k<n ∧ Sized W m x

def Register.bounded (W m n : Nat) : Register K → Prop
  | .run i j x => i<n ∧ j<n ∧ Sized W m x
  | .ret x => Sized W m x

theorem place_ok {f : Cont K} (h : FrameOK W m P f) :
    (place P f).bounded W m P.length := by
  cases f with
  | next => exact ⟨address_lt h.1,address_lt h.2⟩
  | right => exact ⟨address_lt h.1,address_lt h.2.1,h.2.2⟩
  | collect => exact h
  | branch => exact ⟨address_lt h.1,address_lt h.2.1,address_lt h.2.2.1,h.2.2.2⟩

theorem number_ok {x : Control K} (h : ControlOK W m P x) :
    (number P x).bounded W m P.length := by
  cases x with
  | run => exact ⟨address_lt h.1,address_lt h.2.1,h.2.2⟩
  | ret => exact h

end DynamicLIS.Square.RAM
