module

public import DynamicLIS.RamSpare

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

def Storage.packed (W : Nat) (D : Storage K) := AllWords W D.live.mem ∧ AllWords W D.shadow.mem

def Packed (W : Nat) : Stage K → Prop
  | .choose _ _ _ U V => AllWords W U.mem ∧ AllWords W V.mem
  | .load _ _ R Q => AllWords W R.mem ∧ AllWords W Q.mem
  | .beginEdit D _ | .done D _ => D.packed W
  | .run mode s => AllWords W s.mem ∧ AllWords W mode.other
  | .transfer R S _ _ _ _ => AllWords W R.mem ∧ AllWords W S.mem

theorem Frame.packed_finish (hr : AllWords W R.mem) (hf : AllWords W mode.other)
    (hs : (mode.finish R).view.safe W) : Packed W (mode.finish R) := by
  cases mode with
  | boot => exact ⟨hr,hf⟩
  | serve => exact ⟨hr,hf⟩
  | front ed S =>
    have h : Added S.mem (S.cons R.fst.root).mem := .put _ _ .same
    exact ⟨hf.add (h.edit (R:=S.cons R.fst.root) ed) hs.2.heap,hr⟩
  | extend S last =>
    cases last with
    | false => exact ⟨hf,hr⟩
    | true => exact ⟨hr,hf.reset⟩

theorem Packed.tick_ok (h : Packed W s) (hs : (tick s).view.safe W) : Packed W (tick s) := by
  cases s with
  | choose n b xs U V =>
    rw [tick];split <;> exact h
  | load b xs R Q =>
    cases xs with
    | cons A xs => exact ⟨h.1.add (.put _ _ .same) hs.2.2.1,h.2⟩
    | nil => exact ⟨h.1.add (.put _ _ .same) hs.2.heap,h.2⟩
  | beginEdit D ed =>
    have he := Added.edit (B:=D.shadow.mem) (R:=D.shadow) .same ed
    exact ⟨h.2.add he hs.2.heap,h.1⟩
  | run mode cpu =>
    rw [tick] at hs ⊢
    split
    · rename_i hd
      rw [ite_eq_left hd] at hs
      exact Frame.packed_finish (by rw [CPU.ret_mem];exact h.1) h.2 hs
    · rename_i hd
      rw [ite_eq_right hd] at hs
      exact ⟨h.1.add cpu.added hs.2.heap,h.2⟩
  | transfer R S last b src acc =>
    cases src with
    | ptr i => exact ⟨h.1,h.2.add (.put _ _ .same) hs.2.1.1⟩
    | num | key =>
      exact ⟨h.2.add (Added.packet S (.ofBool last) (.num b) acc) hs.2.heap,h.1⟩
  | done => exact h

def PackedDevice (W : Nat) : Device K → Prop
  | .plan .. => True
  | .fill _ _ _ U V => AllWords W U.mem ∧ AllWords W V.mem
  | .active s => Packed W s

theorem PackedDevice.next (h : PackedDevice (limit b) v) (hs : Ready n b v.step) :
    PackedDevice (limit b) v.step := by
  cases v with
  | plan =>
    rw [Device.step]
    split
    · trivial
    exact ⟨Blank.words _ _,Blank.words _ _⟩
  | fill n xs t U V =>
    cases t
    · exact h
    exact ⟨Blank.words _ _,Blank.words _ _⟩
  | active s =>
    change Valid (arena n) n b (tick s) at hs
    exact Packed.tick_ok h hs.safe

theorem PackedDevice.follows (h : PackedDevice (limit b) v)
    (hs : ∀ j,j≤t → Ready n b (v.exec j)) (hi : i≤t) :
    PackedDevice (limit b) (v.exec i) := by
  induction i with
  | zero => exact h
  | succ i ih =>
    have hh := hs _ hi
    rw [Device.exec_add] at hh ⊢
    exact (ih (by omega)).next hh

end DynamicLIS.Square.RAM
