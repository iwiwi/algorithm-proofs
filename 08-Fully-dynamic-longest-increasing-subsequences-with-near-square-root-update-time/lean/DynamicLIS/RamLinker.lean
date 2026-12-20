module

public import DynamicLIS.RamMain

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

variable {code : Layout} {unit : Processor K} {P : List Code} {C : Nat}

/-! Fast generation of the fixed table for executable tests. This
is not a dictionary used by the data structure. -/
open Std

deriving instance Hashable for Op
deriving instance Hashable for Code

def indexCode (P : List Code) (i : Nat) : HashMap Code Nat :=
  (P.zipIdx i).reverse.foldl (fun out z => out.insert z.1 z.2) ∅

theorem index_ok (P : List Code) (i : Nat) (a : Code) :
    (indexCode P i)[a]?.getD (i+P.length)=i+P.idxOf a := by
  induction P generalizing i with
  | nil => simp [indexCode]
  | cons c P ih =>
    have he : indexCode (c::P) i=(indexCode P (i+1)).insert c i := by
      simp [indexCode,List.zipIdx_cons,List.foldl_append]
    rw [he,HashMap.getElem?_insert,List.idxOf_cons]
    cases h : c==a with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte,List.length_cons]
      rw [show i+(P.length+1)=i+1+P.length by omega,ih]
      omega

def cachedAddress (P : List Code) :=
  let index := indexCode P 0
  let size := P.length
  fun (c : Code) => index[c]?.getD size

theorem cachedAddress_eq (P : List Code) : cachedAddress P=addr P := by
  funext c
  simpa only [Nat.zero_add,cachedAddress,addr] using index_ok P 0 c

def instr (pc : Code → Nat) : Code → Instruction
  | .op o => .op o
  | .thenDo a c => .seq (pc a) (pc c)
  | .pair a c => .pair (pc a) (pc c)
  | .branch a c d => .branch (pc a) (pc c) (pc d)
  | .fix a => .fix (pc a)
  | .again => .again

theorem instr_eq (P : List Code) : instr (addr P)=encode P := by
  funext c
  cases c <;> rfl

def fastLink (P : List Code) : Layout :=
  let index := indexCode P 0
  let size := P.length
  let pc := fun (c : Code) => index[c]?.getD size
  ⟨(P.map (instr pc)).toArray,pc .zero,pc bootstrap,pc advanceCopy,pc liveCode,pc backupCode⟩

theorem fastLink_eq (P : List Code) : fastLink P=link P := by
  have he : (fun c : Code => (indexCode P 0)[c]?.getD P.length)=addr P := cachedAddress_eq P
  have hc : ∀ c : Code,(indexCode P 0)[c]?.getD P.length=addr P c := congrFun he
  simp only [fastLink,hc,instr_eq,link,assemble]

end DynamicLIS.Square.RAM
