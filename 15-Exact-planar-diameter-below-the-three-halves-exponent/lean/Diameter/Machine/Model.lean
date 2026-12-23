module

public import Std

@[expose] public section

/-!
# A functional random access machine

The program is fixed finite syntax. The input contains no code.
All components are immutable. Environments use a linked stack, and
access pays for traversing that stack. A closure is a pointer to a
subprogram together with a pointer to its environment. In an activation
the argument is at position zero and the closure itself is at one.
The arithmetic model here is exact integer arithmetic. Sequences support
the usual operations of a persistent random access sequence, including
a range represented by its endpoints. We charge by primitive operations.
-/

namespace Diameter.Machine

inductive Op
  | add | sub | mul | div | rem | max | min | cut | bit | log
  | eq | lt | le | pair | left | right
  | empty | range | cons | join | size | get | take | drop | reverse

inductive Kind
  | nat | int | bit | list | option | sum | prod | record | tagged

inductive Code
  | env
  | slot (i : Nat)
  | lit (x : Int)
  | op (o : Op) (x y : Code)
  | branch (test yes no : Code)
  | bind (rhs body : Code)
  | enter (args body : Code)
  | close (body : Code)
  | apply (fn arg : Code)
  | cases (kind : Kind) (key : Code) (arms : List Code)

inductive Word
  | int (v : Int)
  | pair (x y : Word)
  | seq (vs : List Word)
  | proc (body : Code) (env : Word)

namespace Word

def num : Word → Int
  | .int i => i
  | _ => 0

def nat (v : Word) := v.num.toNat

def list : Word → List Word
  | .seq xs => xs
  | _ => []

def left : Word → Word
  | .pair x _ => x
  | _ => .int 0

def right : Word → Word
  | .pair _ y => y
  | _ => .int 0

def atPos (v : Word) : Nat → Word
  | 0 => v.left
  | i+1 => v.right.atPos i

def number (i : Nat) := int i

def bit (b : Bool) := int (if b then 1 else 0)

end Word

/-- Decode one constructor. The second component is a tuple of fields.
The general tagged case reads the tag and the payload of a pair. -/
def Kind.opening (w : Word) : Kind → Nat × Word
  | .nat => (if w.nat = 0 then 0 else 1, .pair (.number (w.nat-1)) (.int 0))
  | .int => (if w.num < 0 then 1 else 0,
      .pair (.number (if w.num < 0 then w.num.natAbs-1 else w.num.natAbs)) (.int 0))
  | .bit => (w.nat, .int 0)
  | .list => (if w.list.isEmpty then 0 else 1,
      .pair (w.list.headD (.int 0)) (.pair (.seq w.list.tail) (.int 0)))
  | .option | .sum => (w.left.nat, .pair w.right (.int 0))
  | .prod => (0, .pair w.left (.pair w.right (.int 0)))
  | .record => (0, w)
  | .tagged => (w.left.nat, w.right)

def Op.act (x y : Word) : Op → Word
  | .add => .int (x.num + y.num)
  | .sub => .int (x.num - y.num)
  | .mul => .int (x.num * y.num)
  | .div => .int (x.num / y.num)
  | .rem => .int (x.num % y.num)
  | .max => .int (Max.max x.num y.num)
  | .min => .int (Min.min x.num y.num)
  | .cut => .number x.nat
  | .bit => .number (1 <<< x.nat)
  | .log => .number x.nat.log2
  | .eq => .bit (decide (x.num = y.num))
  | .lt => .bit (decide (x.num < y.num))
  | .le => .bit (decide (x.num ≤ y.num))
  | .pair => .pair x y
  | .left => x.left
  | .right => x.right
  | .empty => .seq []
  | .range => .seq ((List.range x.nat).map Word.number)
  | .cons => .seq (x :: y.list)
  | .join => .seq (x.list ++ y.list)
  | .size => .number x.list.length
  | .get => x.list[y.nat]?.getD (.int 0)
  | .take => .seq (x.list.take y.nat)
  | .drop => .seq (x.list.drop y.nat)
  | .reverse => .seq x.list.reverse

/-- Big step evaluation with an upper bound on work. Both branches are
present in the syntax. Only the selected branch executes. -/
inductive Runs : Code → Word → Word → Nat → Prop
  | env : Runs .env s s 1
  | slot : Runs (.slot i) s (s.atPos i) (i+1)
  | lit : Runs (.lit i) s (.int i) 1
  | op : Runs p s x a → Runs q s y b → Runs (.op o p q) s (o.act x y) (a+b+1)
  | yes : Runs t s z a → z.num ≠ 0 → Runs p s x b → Runs (.branch t p q) s x (a+b+1)
  | no : Runs t s z a → z.num = 0 → Runs q s x b → Runs (.branch t p q) s x (a+b+1)
  | bind : Runs p s x a → Runs q (.pair x s) y b → Runs (.bind p q) s y (a+b+1)
  | enter : Runs p s x a → Runs q x y b → Runs (.enter p q) s y (a+b+1)
  | close : Runs (.close p) s (.proc p s) 1
  | apply : Runs p s (.proc r e) a → Runs q s x b →
      Runs r (.pair x (.pair (.proc r e) e)) y c → Runs (.apply p q) s y (a+b+c+1)
  | cases : Runs p s z a → arms[(h.opening z).1]? = some q →
      Runs q (.pair (h.opening z).2 s) y b →
      Runs (.cases h p arms) s y (a+b+arms.length+1)
  | more : Runs p s x a → a ≤ b → Runs p s x b

end Diameter.Machine
