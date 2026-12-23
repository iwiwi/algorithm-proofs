module

public import Convolution.Relation

@[expose] public section
set_option autoImplicit false

namespace MSSC

variable {A B C D E I J : Type}

/-- Key sizes. The constant overhead of delimiting fields depends only on the type. -/
inductive Key : {A : Type} → [Model A] → (A → Nat) → Prop
  | bool : Key (fun _ : Bool => 1)
  | nat : Key bits
  | int : Key (fun a : Int => bits a.natAbs)
  | prod {A B : Type} [Model A] [Model B] {k : A → Nat} {l : B → Nat} : Key k → Key l →
      Key (fun p : A × B => k p.1 + l p.2 + 1)
  | list {A : Type} [Model A] {k : A → Nat} : Key k → Key (fun xs : List A => mass xs (fun x => k x + 1) + 1)

/-- Binary arithmetic instructions. Quotients and remainders use Euclidean division. -/
inductive Arith : (Int → Int → Int) → Type
  | add : Arith (· + ·)
  | sub : Arith (· - ·)
  | mul : Arith (· * ·)
  | div : Arith (· / ·)
  | mod : Arith (· % ·)
  | le : Arith (fun a b => if a ≤ b then 1 else 0)
  | min : Arith Min.min
  | max : Arith Max.max

/-- A uniform bound used on the bit length of all scatter inputs. -/
def maxInput (l : List (A × Int)) := l.foldr (fun p b => max (bits p.2.natAbs) b) 0

/-- Group records by key, preserving their order. Missing keys get the empty list. -/
def group [DecidableEq A] (xs : List (A × B)) (k : A) : List B :=
  (xs.filter (fun p => decide (p.1 = k))).map Prod.snd

/-- Accumulate signed integer records by key. Missing keys get zero. -/
def scatter [DecidableEq A] (xs : List (A × Int)) (k : A) : Int :=
  (group xs k).sum

end MSSC
