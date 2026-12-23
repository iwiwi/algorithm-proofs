module

public import Convolution.Keys

@[expose] public section
set_option autoImplicit false

/-! Every primitive of the proof calculus is realized by a single
first-order instruction. Both its output and its charge must agree. -/

namespace MSSC
variable {A B : Type} [Model A] [Model B]

structure Implements (f : A → B) (c : A → Nat) where
  op : Instruction
  realizes : ∀ x d, fits x d → fits (f x) (op.act d) ∧ op.charge d = c x

def Arith.label {f : Int → Int → Int} : Arith f → Arithmetic
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .div => .div
  | .mod => .mod
  | .le => .le
  | .min => .min
  | .max => .max

theorem Arithmetic.cost_le (a : Arithmetic) (u v : Nat) : a.cost u v ≤ (u+v)^2 := by
  have h : u*v ≤ (u+v)^2 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul (Nat.le_add_right ..) (Nat.le_add_left ..)
  cases a <;> first | exact h | exact Nat.le_self_pow (by decide : 2 ≠ 0) _

namespace Implements

def copy (A : Type) [Model A] : Implements (id (α := A)) (fun _ => 1) :=
  ⟨.copy,fun _ _ h => ⟨h,rfl⟩⟩

def fst (A B : Type) [Model A] [Model B] : Implements (@Prod.fst A B) (fun _ => 1) := by
  refine ⟨.fst,fun _ _ h => ?_⟩
  obtain ⟨_,_,rfl,h,_⟩ := h
  exact ⟨h,rfl⟩

def snd (A B : Type) [Model A] [Model B] : Implements (@Prod.snd A B) (fun _ => 1) := by
  refine ⟨.snd,fun _ _ h => ?_⟩
  obtain ⟨_,_,rfl,_,h⟩ := h
  exact ⟨h,rfl⟩

def lit (A : Type) [Model A] (v : Int) : Implements (fun _ : A => v) (fun _ => 1) :=
  ⟨.lit v,fun _ _ _ => ⟨fits_int.mpr rfl,rfl⟩⟩

def bitSize : Implements bits bits := by
  refine ⟨.bitSize,fun _ _ h => ?_⟩
  rw [fits_nat.mp h]
  exact ⟨fits_nat.mpr rfl,rfl⟩

def cast : Implements (fun v : Nat => (v:Int)) bits := by
  refine ⟨.cast,fun _ _ h => ?_⟩
  rw [fits_nat.mp h]
  exact ⟨fits_int.mpr rfl,rfl⟩

def toNat : Implements Int.toNat (fun v => bits v.natAbs) := by
  refine ⟨.toNat,fun _ _ h => ?_⟩
  rw [fits_int.mp h]
  exact ⟨fits_nat.mpr rfl,rfl⟩

def move (up : Bool) : Implements (fun p : Int × Nat => dyadic up p.1 p.2)
    (fun p => bits p.1.natAbs + p.2 + 2) := by
  refine ⟨.move up,fun _ _ h => ?_⟩
  obtain ⟨_,_,rfl,h,g⟩ := h
  rw [fits_int.mp h,fits_nat.mp g]
  exact ⟨fits_int.mpr rfl,rfl⟩

def compute (j : Arithmetic) : Implements (fun p : Int × Int => j.apply p.1 p.2)
    (fun p => j.cost (bits p.1.natAbs) (bits p.2.natAbs)) := by
  refine ⟨.compute j,fun _ _ h => ?_⟩
  obtain ⟨_,_,rfl,h,g⟩ := h
  rw [fits_int.mp h,fits_int.mp g]
  exact ⟨fits_int.mpr rfl,rfl⟩

def arith {f : Int → Int → Int} (h : Arith f) :
    Implements (fun p : Int × Int => f p.1 p.2) (fun p => h.label.cost (bits p.1.natAbs) (bits p.2.natAbs)) := by
  cases h with
  | add => exact compute .add
  | sub => exact compute .sub
  | mul => exact compute .mul
  | div => exact compute .div
  | mod => exact compute .mod
  | le => exact compute .le
  | min => exact compute .min
  | max => exact compute .max

def eq [DecidableEq A] {k : A → Nat} (hk : Key k) :
    Implements (fun p : A × A => decide (p.1 = p.2)) (fun p => k p.1 + k p.2) := by
  refine ⟨.eq,fun x _ h => ?_⟩
  obtain ⟨_,_,rfl,h,g⟩ := h
  simp only [fits_bool,Instruction.act,Instruction.charge,Datum.fst,Datum.snd,
    hk.paths h g,hk.width h,hk.width g,true_and]

def nil (A B : Type) [Model A] [Model B] :
    Implements (fun _ : A => ([] : List B)) (fun _ => 1) := ⟨.nil,fun _ _ _ => ⟨fits_nil,rfl⟩⟩

def cons (A : Type) [Model A] :
    Implements (fun p : A × List A => p.1 :: p.2) (fun _ => 1) := by
  refine ⟨.cons,fun _ _ h => ?_⟩
  obtain ⟨_,_,rfl,h,g⟩ := h
  exact ⟨fits_cons h g,rfl⟩

def empty (A : Type) [Model A] : Implements (@List.isEmpty A) (fun _ => 1) := by
  refine ⟨.empty,fun _ _ h => ?_⟩
  obtain ⟨_,rfl,h⟩ := h
  cases h <;> exact ⟨fits_bool.mpr rfl,rfl⟩

def tail (A : Type) [Model A] : Implements (@List.tail A) (fun _ => 1) := by
  refine ⟨.tail,fun _ _ h => ?_⟩
  obtain ⟨_,rfl,h⟩ := h
  cases h with
  | nil => exact ⟨fits_nil,rfl⟩
  | cons _ g => exact ⟨⟨_,rfl,g⟩,rfl⟩

def head (A : Type) [Model A] :
    Implements (fun p : List A × A => p.1.headD p.2) (fun _ => 1) := by
  refine ⟨.head,fun ⟨l,x⟩ _ h => ?_⟩
  obtain ⟨_,_,rfl,⟨u,rfl,h⟩,g⟩ := h
  cases h with
  | nil => exact ⟨g,rfl⟩
  | cons e _ => exact ⟨e,rfl⟩

def length (A : Type) [Model A] :
    Implements (@List.length A) (fun l => l.length+1) := by
  refine ⟨.length,fun _ _ h => ?_⟩
  obtain ⟨_,rfl,h⟩ := h
  simp only [fits_nat,Instruction.act,Instruction.charge,Datum.get_items,h.length,true_and]

def range : Implements List.range (fun v => (v+1)*bits v) := by
  refine ⟨.range,fun _ _ h => ?_⟩
  rw [fits_nat.mp h]
  exact ⟨⟨_,rfl,Linked.map_nat _⟩,rfl⟩

def zip (A B : Type) [Model A] [Model B] :
    Implements (fun p : List A × List B => p.1.zip p.2) (fun p => p.1.length+1) := by
  refine ⟨.zip,fun _ _ h => ?_⟩
  obtain ⟨_,_,rfl,⟨u,rfl,h⟩,⟨v,rfl,g⟩⟩ := h
  simp only [Instruction.act,Instruction.charge,Datum.fst,Datum.snd,Datum.get_items,Datum.store_zip,h.length,and_true]
  exact ⟨_,rfl,h.zip g⟩

def flatten (A : Type) [Model A] :
    Implements (@List.flatten A) (fun l => mass l (fun r => r.length+1)) := by
  refine ⟨.flatten,fun _ _ h => ?_⟩
  obtain ⟨_,rfl,h⟩ := h
  simp only [Instruction.act,Instruction.charge,Datum.get_items]
  refine ⟨⟨_,rfl,h.flatten⟩,(h.cost ?_).symm⟩
  intro x d e
  obtain ⟨_,rfl,e⟩ := e
  simp only [Datum.get_items,e.length]

def get (B : Type) [Model B] {k : A → Nat} (hk : Key k) :
    Implements (fun p : (A → B) × A => p.1 p.2) (fun p => k p.2) := by
  refine ⟨.get,fun _ _ h => ?_⟩
  obtain ⟨u,v,rfl,h,g⟩ := h
  exact ⟨h _ _ g,(hk.width g).symm⟩

def group (B : Type) [Model B] [DecidableEq A] {k : A → Nat} (hk : Key k) :
    Implements (fun l : List (A × B) => MSSC.group l) (fun l => mass l (fun p => k p.1+1)) := by
  refine ⟨.group,fun _ _ h => ?_⟩
  obtain ⟨_,rfl,h⟩ := h
  simp only [Instruction.act,Instruction.charge,Datum.get_items]
  refine ⟨hk.group h,(h.cost ?_).symm⟩
  intro _ _ e
  obtain ⟨_,_,rfl,e,_⟩ := e
  exact congrArg (· + 1) (hk.width e)

def scatter [DecidableEq A] {k : A → Nat} (hk : Key k) :
    Implements (fun l : List (A × Int) => MSSC.scatter l)
      (fun l => mass l (fun p => k p.1 + (maxInput l + bits l.length))) := by
  refine ⟨.scatter,fun _ _ h => ?_⟩
  obtain ⟨_,rfl,h⟩ := h
  simp only [Instruction.act,Instruction.charge,Datum.get_items,h.length,maxInput_eq h]
  refine ⟨hk.scatter h,(h.cost ?_).symm⟩
  intro _ _ e
  obtain ⟨_,_,rfl,e,_⟩ := e
  rw [hk.width e]
  rfl

end Implements
end MSSC
