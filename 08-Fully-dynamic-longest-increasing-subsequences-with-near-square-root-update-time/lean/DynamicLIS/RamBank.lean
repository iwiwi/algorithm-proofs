module

public import DynamicLIS.RamBuffer

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace DynamicLIS.Square.RAM
open Machine Dual

variable {K : Type} {x y z : Value K} {a c : Code}
  {i j k m n W t u b lo hi : Nat} {ed : Edit K} {ws xs ys : List K} {A : K}
  {f d r w : Ref K} {last : Bool}

variable {B B' : Buffer K}

structure Bank (K : Type) where
  mem : Buffer K
  root : Ref K

structure Storage (K : Type) where
  live : Bank K
  shadow : Bank K

def Bank.view (R : Bank K) : Region K := ⟨R.mem.view,R.root⟩

def Storage.view (D : Storage K) : Store K := ⟨D.live.view,D.shadow.view⟩
def Storage.report (D : Storage K) := D.view.report

structure Blank (K : Type) where
  mem : Buffer K
  empty : mem.view=Region.fresh.heap

def Blank.allocate (cap : Nat) : Blank K := ⟨.zero cap,Buffer.view_zero _⟩
def Blank.bank (Q : Blank K) : Bank K := ⟨Q.mem,.num 0⟩

theorem Blank.view (Q : Blank K) : Q.bank.view=Region.fresh := by
  simp only [bank,Bank.view,Q.empty]
  rfl

def Bank.discard (R : Bank K) : Bank K := ⟨R.mem.reset,.num 0⟩
def Bank.cons (R : Bank K) (r : Ref K) : Bank K :=
  ⟨R.mem.push r R.root,.ptr R.mem.used⟩

def Bank.fst (R : Bank K) : Bank K := ⟨R.mem,R.view.read.1⟩
def Bank.snd (R : Bank K) : Bank K := ⟨R.mem,R.view.read.2⟩

def Bank.withEdit (R : Bank K) (ed : Edit K) :=
  let sub : Bank K := ⟨R.mem,.ofBool (isSub ed)⟩
  let E := (sub.cons (.num (rankOf ed))).cons (atom (valueOf ed))
  Bank.cons ⟨E.mem,R.root⟩ E.root

def Bank.withPacket (R : Bank K) (flag cap words : Ref K) : Bank K :=
  ((Bank.cons ⟨R.mem,words⟩ cap).cons flag).cons R.root

theorem Bank.view_discard (R : Bank K) : R.discard.view=R.view.discard := rfl
theorem Bank.view_cons (R : Bank K) (r : Ref K) : (R.cons r).view=R.view.cons r := by
  simp only [view,cons,Region.cons,Buffer.view_push]
  rfl

theorem Bank.view_fst (R : Bank K) : R.fst.view=R.view.fst := rfl
theorem Bank.view_snd (R : Bank K) : R.snd.view=R.view.snd := rfl

theorem Bank.view_edit (R : Bank K) (ed : Edit K) :
    (R.withEdit ed).view=R.view.withEdit ed := by
  simp only [withEdit,cons,view,Region.withEdit,Region.cons,Buffer.view_push,
    (Buffer.writes _ _ _).1,Heap.push]
  rfl

theorem Bank.view_packet (R : Bank K) (f c w : Ref K) :
    (R.withPacket f c w).view=R.view.withPacket f c w := by
  simp only [withPacket,cons,view,Region.withPacket,Region.cons,Buffer.view_push,
    (Buffer.writes _ _ _).1,Heap.push]
  rfl

end DynamicLIS.Square.RAM
