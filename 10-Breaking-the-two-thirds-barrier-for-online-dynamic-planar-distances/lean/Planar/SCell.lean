module
public import Planar.Machine
public import Planar.QMass

@[expose] public section

/- A strict functional pointer machine. Records hold two references.
   A numeric object stores an exact signed integer. The cost of a
   numerical operation includes an allowance quadratic in the bit
   lengths. Nodes with arbitrary subtrees can only be taken apart one
   field at a time. There is no comparison instruction for records. -/
namespace Planar.SCPU

namespace Cell

def head : Cell → Cell
  | .pair x _ => x
  | _ => .nil

def tail : Cell → Cell
  | .pair _ x => x
  | _ => .nil

def value : Cell → Int
  | .atom z => z
  | _ => 0

def nilp : Cell → Bool
  | .nil => true
  | _ => false

def pairp : Cell → Bool
  | .pair .. => true
  | _ => false

def list := seq id

@[simp] theorem hd (x y : Cell) : (pair x y).head = x := rfl
@[simp] theorem tl (x y : Cell) : (pair x y).tail = y := rfl
@[simp] theorem val (a : Int) : (atom a).value = a := rfl
@[simp] theorem val_nat (a : Nat) : (nat a).value = a := rfl
@[simp] theorem bit_nil (b : Bool) : (bit b).nilp = !b := by cases b <;> rfl
@[simp] theorem nil_bit : bit false = nil := rfl
@[simp] theorem no_nil (x y : Cell) : (pair x y).nilp = false := rfl
@[simp] theorem is_nil : nil.nilp = true := rfl
@[simp] theorem nil_head : nil.head = nil := rfl
@[simp] theorem nil_tail : nil.tail = nil := rfl
@[simp] theorem empty (f : V → Cell) : seq f [] = nil := rfl
@[simp] theorem cons (f : V → Cell) (x : V) (xs : List V) :
    seq f (x::xs) = pair (f x) (seq f xs) := rfl
theorem bool_inj {b c : Bool} (e : bit b = bit c) : b = c := by
  cases b <;> cases c <;> first | rfl | contradiction

theorem seq_size (xs : List V) (f : V → Cell) :
    (seq f xs).weight = xs.length + Credit.total (fun x => (f x).weight) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [cons,weight,ih,List.length_cons,Credit.total];omega

end Cell

open Cell

def Op.out (x : Cell) : Op → Cell
  | .keep => x
  | .left => x.head
  | .right => x.tail
  | .null => .nil
  | .empty => bit x.nilp
  | .record => bit x.pairp
  | .literal z => .atom z
  | .math b => b.out x.head.value x.tail.value

def Op.price (x : Cell) : Op → Nat
  | .literal z => 1 + bits z
  | .math b => 1 + (bits x.head.value + bits x.tail.value +
      (Op.out x (.math b)).weight)^2
  | _ => 1

theorem Op.positive (p : Op) (x : Cell) : 0 < p.price x := by
  cases p <;> simp only [price] <;> omega

end Planar.SCPU
