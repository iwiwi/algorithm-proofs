module

public import DynamicLIS.MachineClean

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace DynamicLIS.Machine

variable {K : Type} {x y z : Value K} {p q r : Ref K}
  {i j k n m W t u : Nat} {self a b c : Code}
  {h g : Heap K} {s s' s'' : State K} {l : List (Cont K)} {rom : List Code}

/-- All possible control addresses of one closed code tree. Repeated
entries are harmless. No computation constructs a fresh code tree. -/
def Code.image : Code → List Code
  | .op o => [.op o]
  | .again => [.again]
  | .fix a => .fix a :: a.image
  | .pair a b => .pair a b :: (a.image++b.image)
  | .thenDo a b => .thenDo a b :: (a.image++b.image)
  | .branch a b c => .branch a b c :: (a.image++b.image++c.image)

def Known (rom : List Code) (a : Code) := a.image ⊆ rom

theorem Known.address (ha : Known rom a) :
    ∃ i,i<rom.length ∧ rom[i]?=some a := by
  have hm : a∈rom := ha (by cases a <;> simp [Code.image])
  obtain ⟨i,h⟩ := List.mem_iff_getElem?.mp hm
  exact ⟨i,(List.getElem?_eq_some_iff.mp h).choose,h⟩

theorem Known.next (ha : Known rom (.thenDo a b)) : Known rom a ∧ Known rom b := by
  simp only [Known,Code.image,List.cons_subset,List.append_subset] at ha
  exact ha.2

theorem Known.both (ha : Known rom (.pair a b)) : Known rom a ∧ Known rom b := by
  simp only [Known,Code.image,List.cons_subset,List.append_subset] at ha
  exact ha.2

theorem Known.test (ha : Known rom (.branch a b c)) :
    Known rom a ∧ Known rom b ∧ Known rom c := by
  simp only [Known,Code.image,List.cons_subset,List.append_subset] at ha
  exact ⟨ha.2.1.1,ha.2.1.2,ha.2.2⟩

theorem Known.fix (ha : Known rom (.fix a)) : Known rom a := by
  simp only [Known,Code.image,List.cons_subset] at ha
  exact ha.2

def FrameOK (W n : Nat) (rom : List Code) : Cont K → Prop
  | .next s a => Known rom s ∧ Known rom a
  | .right s a x => Known rom s ∧ Known rom a ∧ Sized W n x
  | .collect x => Sized W n x
  | .branch s a b x => Known rom s ∧ Known rom a ∧ Known rom b ∧ Sized W n x

def StackOK (W n : Nat) (rom : List Code) (l : List (Cont K)) :=
  ∀ c∈l,FrameOK W n rom c

def ControlOK (W n : Nat) (rom : List Code) : Control K → Prop
  | .run s a x => Known rom s ∧ Known rom a ∧ Sized W n x
  | .ret x => Sized W n x

structure Valid (W : Nat) (rom : List Code) (s : State K) : Prop where
  heap : Clean W s.mem
  stack : StackOK W s.mem.used rom s.stack
  ctrl : ControlOK W s.mem.used rom s.ctrl

variable {f : Cont K}

theorem StackOK.cons (hl : StackOK W n rom l) (hf : FrameOK W n rom f) :
    StackOK W n rom (f::l) := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl|hc
  · exact hf
  exact hl c hc

theorem StackOK.split (hl : StackOK W n rom (f::l)) :
    FrameOK W n rom f ∧ StackOK W n rom l :=
  ⟨hl _ List.mem_cons_self,fun _ h => hl _ (List.mem_cons_of_mem _ h)⟩

theorem StackOK.mono (hl : StackOK W n rom l) (hn : n≤m) :
    StackOK W m rom l := by
  intro c hc
  have hf := hl _ hc
  cases c with
  | next => exact hf
  | right => exact ⟨hf.1,hf.2.1,hf.2.2.mono hn⟩
  | collect => exact Sized.mono hf hn
  | branch => exact ⟨hf.1,hf.2.1,hf.2.2.1,hf.2.2.2.mono hn⟩

end DynamicLIS.Machine
