module

public import DynamicLIS.RamAccess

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

/-- A static instruction is one tag with at most three literal
addresses. Primitive operator tags belong to a fixed finite alphabet. -/
inductive Instruction where
  | op (o : Op)
  | seq (a c : Nat)
  | pair (a c : Nat)
  | branch (a c d : Nat)
  | fix (a : Nat)
  | again

/-- These functions compute a fixed ROM layout. Address lookup here
is only a relation between representations. The numeric interpreter
never searches for a program node by its contents. -/
def addr (P : List Code) (a : Code) := P.idxOf a

def encode (P : List Code) : Code → Instruction
  | .op o => .op o
  | .thenDo a c => .seq (addr P a) (addr P c)
  | .pair a c => .pair (addr P a) (addr P c)
  | .branch a c d => .branch (addr P a) (addr P c) (addr P d)
  | .fix a => .fix (addr P a)
  | .again => .again

def assemble (P : List Code) := (P.map (encode P)).toArray

def Instruction.fits (n : Nat) : Instruction → Prop
  | .op _ | .again => True
  | .seq a c | .pair a c => a<n ∧ c<n
  | .branch a c d => a<n ∧ c<n ∧ d<n
  | .fix a => a<n

theorem address_lt (h : Known P a) : addr P a<P.length := by
  apply List.idxOf_lt_length_iff.mpr
  exact h (by cases a <;> simp [Code.image])

theorem address_get (h : a∈P) : P[addr P a]?=some a := by
  unfold addr
  induction P with
  | nil => cases h
  | cons c P ih =>
    by_cases he : c=a
    · subst c
      simp
    have hn : a∈P := (List.mem_cons.mp h).resolve_left (Ne.symm he)
    have hb : (c==a)=false := Bool.eq_false_iff.mpr (mt eq_of_beq he)
    simp [List.idxOf_cons,hb,ih hn]

theorem assemble_size (P : List Code) : (assemble P).size=P.length := by
  simp [assemble]

theorem encode_ok (h : Known P a) : (encode P a).fits P.length := by
  cases a with
  | op | again => trivial
  | thenDo => exact ⟨address_lt h.next.1,address_lt h.next.2⟩
  | pair => exact ⟨address_lt h.both.1,address_lt h.both.2⟩
  | branch => exact ⟨address_lt h.test.1,address_lt h.test.2.1,address_lt h.test.2.2⟩
  | fix => exact address_lt h.fix

theorem fetch (h : Known P a) :
    (assemble P)[addr P a]?=some (encode P a) := by
  have hm := List.idxOf_lt_length_iff.mp (show P.idxOf a<P.length from address_lt h)
  simp only [assemble,List.getElem?_toArray,List.getElem?_map,address_get hm,Option.map_some]

theorem contained (h : Known P a) (hc : c∈a.image) : Known P c := by
  induction a with
  | op | again =>
    simp only [Code.image,List.mem_singleton] at hc
    subst c;exact h
  | thenDo a b ih ij | pair a b ih ij =>
    have he : Known P a ∧ Known P b := by first | exact h.next | exact h.both
    simp only [Code.image,List.mem_cons,List.mem_append] at hc
    rcases hc with rfl|hc|hc
    · exact h
    · exact ih he.1 hc
    exact ij he.2 hc
  | branch a b d ih ij ik =>
    have he := h.test
    simp only [Code.image,List.mem_cons,List.mem_append] at hc
    rcases hc with rfl|(hc|hc)|hc
    · exact h
    · exact ih he.1 hc
    · exact ij he.2.1 hc
    exact ik he.2.2 hc
  | fix a ih =>
    simp only [Code.image,List.mem_cons] at hc
    rcases hc with rfl|hc
    · exact h
    exact ih h.fix hc

end DynamicLIS.Square.RAM
