module
public import Reach.WordCompile

@[expose] public section

/-! A first-order pointer program calculus. Words and pairs are untyped at run time. Reduction cost counts every constructor, test and loop iteration. -/
namespace Reach.Word
open Model
inductive Data where
  | atom (x : Nat)
  | pair (x y : Data)
  deriving Repr, DecidableEq

inductive Term where
  | pass
  | lit (v : Nat)
  | fst
  | snd
  | math (op : BOp)
  | seq (f g : Term)
  | both (f g : Term)
  | cond (f g : Term)
  | repeat (f : Term)

def test (a b : Nat) (z : Data) : Data :=
  .pair (.atom a) (.pair (.atom b) z)

def binary (op : BOp) (x y : Nat) : Nat := match op with
  | .plus => x + y
  | .minus => x - y
  | .times => x*y
  | .div => x/y
  | .mod => x%y
  | .band => x &&& y
  | .bor => x ||| y
  | .bxor => x ^^^ y

/-- Partial evaluation. The bound applies to newly introduced atoms.
Subtraction is exact on nonnegative differences. -/
inductive Eval (B : Nat) : Term → Data → Nat → Data → Prop
  | pass {x} : Eval B .pass x 1 x
  | lit {x v} : v < B → Eval B (.lit v) x 1 (.atom v)
  | fst {x y} : Eval B .fst (.pair x y) 1 x
  | snd {x y} : Eval B .snd (.pair x y) 1 y
  | math {op a b} : (op = .minus → b ≤ a) → binary op a b < B →
      Eval B (.math op) (.pair (.atom a) (.atom b)) 1 (.atom (binary op a b))
  | seq {x y z t u f g} : Eval B f x t y → Eval B g y u z → Eval B (.seq f g) x (t+u+1) z
  | both {x y z t u f g} : Eval B f x t y → Eval B g x u z →
      Eval B (.both f g) x (t+u+1) (.pair y z)
  | yes {x y t f g a b} : a ≤ b → Eval B f x t y → Eval B (.cond f g) (test a b x) (t+1) y
  | no {x y t f g a b} : ¬a ≤ b → Eval B g x t y → Eval B (.cond f g) (test a b x) (t+1) y
  | stop {x y t f a b} : Eval B f x t (test a b y) → a ≤ b → Eval B (.repeat f) x (t+1) y
  | again {x y z t u f a b} : Eval B f x t (test a b y) → ¬a ≤ b →
      Eval B (.repeat f) y u z → Eval B (.repeat f) x (t+u+1) z

variable {w s t u i j k n : Nat} {M N Q : Mem} {p : Code}
variable {f g : Block} {a b c : Nat} {op : BOp}

theorem exact_binary (l : op = .minus → b ≤ a) (h : binary op a b < 2^w) :
    applyOp w op a b = binary op a b := by
  cases op <;> simp only [applyOp,binary] at * <;> try exact Nat.mod_eq_of_lt h
  have p := l trivial
  rw [show a+2^w-b=a-b+2^w by omega,Nat.add_mod_right,Nat.mod_eq_of_lt h]

theorem Eval.widen {B C : Nat} {r : Term} {x y : Data} (e : Eval B r x t y) (h : B ≤ C) :
    Eval C r x t y := by
  induction e with
  | pass => exact .pass
  | lit t => exact .lit (Nat.lt_of_lt_of_le t h)
  | fst => exact .fst
  | snd => exact .snd
  | math l t => exact .math l (Nat.lt_of_lt_of_le t h)
  | seq _ _ a b => exact .seq a b
  | both _ _ a b => exact .both a b
  | yes t _ a => exact .yes t a
  | no t _ a => exact .no t a
  | stop _ t a => exact .stop a t
  | again _ t _ a b => exact .again a t b

end Reach.Word
