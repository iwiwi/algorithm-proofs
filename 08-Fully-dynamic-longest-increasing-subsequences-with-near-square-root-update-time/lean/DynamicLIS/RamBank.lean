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

theorem Blank.view (Q : Blank K) : Q.bank.view=Region.fresh := by
  simp only [bank,Bank.view,Q.empty]
  rfl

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
