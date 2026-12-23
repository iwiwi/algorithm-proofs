module

public import Convolution.Machine

@[expose] public section
set_option autoImplicit false

/-! Primitive programs with their work bounds. Only arithmetic labels
and literal data survive in the generated instructions. -/

namespace MSSC.Work

def id {A I : Type} [Model A] {n : I → Nat} (x : I → A) : Work n x x (fun _ => 1) :=
  atom x (.copy _)

def fst {A B I : Type} [Model A] [Model B] {n : I → Nat} (x : I → A × B) : Work n x (fun i => (x i).1) (fun _ => 1) :=
  atom x (.fst _ _)

def snd {A B I : Type} [Model A] [Model B] {n : I → Nat} (x : I → A × B) : Work n x (fun i => (x i).2) (fun _ => 1) :=
  atom x (.snd _ _)

def lit {A I : Type} [Model A] {n : I → Nat} (x : I → A) (c : Int) : Work n x (fun _ => c) (fun _ => 1) :=
  atom x (.lit _ c)

def bitSize {I : Type} {n : I → Nat} (x : I → Nat) :
    Work n x (fun i => bits (x i)) (fun i => bits (x i)) :=
  atom x .bitSize

def cast {I : Type} {n : I → Nat} (x : I → Nat) :
    Work n x (fun i => (x i : Int)) (fun i => bits (x i)) :=
  atom x .cast

def toNat {I : Type} {n : I → Nat} (x : I → Int) :
    Work n x (fun i => (x i).toNat) (fun i => bits (x i).natAbs) :=
  atom x .toNat

def «calc» {I : Type} {n : I → Nat} (x y : I → Int) {op : Int → Int → Int} (inst : Arith op) :
    Work n (fun i => (x i, y i)) (fun i => op (x i) (y i))
      (fun i => (bits (x i).natAbs + bits (y i).natAbs)^2) :=
  (atom (fun i => (x i, y i)) (.arith inst)).budget
    (.by_le fun _ => Arithmetic.cost_le ..)

def eq {A I : Type} [Model A] {n : I → Nat} [DecidableEq A] (x y : I → A) {k : A → Nat} (inst : Key k) :
    Work n (fun i => (x i, y i)) (fun i => decide (x i = y i)) (fun i => k (x i) + k (y i)) :=
  atom (fun i => (x i, y i)) (.eq inst)

def nil {A B I : Type} [Model A] [Model B] {n : I → Nat} (x : I → A) : Work n x (fun _ => ([] : List B)) (fun _ => 1) :=
  atom x (.nil _ _)

def cons {A I : Type} [Model A] {n : I → Nat} (x : I → A) (xs : I → List A) :
    Work n (fun i => (x i, xs i)) (fun i => x i :: xs i) (fun _ => 1) :=
  atom (fun i => (x i, xs i)) (.cons _)

def empty {A I : Type} [Model A] {n : I → Nat} (xs : I → List A) :
    Work n xs (fun i => (xs i).isEmpty) (fun _ => 1) :=
  atom xs (.empty _)

def tail {A I : Type} [Model A] {n : I → Nat} (xs : I → List A) :
    Work n xs (fun i => (xs i).tail) (fun _ => 1) :=
  atom xs (.tail _)

def head {A I : Type} [Model A] {n : I → Nat} (xs : I → List A) (x : I → A) :
    Work n (fun i => (xs i, x i)) (fun i => (xs i).headD (x i)) (fun _ => 1) :=
  atom (fun i => (xs i, x i)) (.head _)

def length {A I : Type} [Model A] {n : I → Nat} (xs : I → List A) :
    Work n xs (fun i => (xs i).length) (fun i => (xs i).length + 1) :=
  atom xs (.length _)

def range {I : Type} {n : I → Nat} (x : I → Nat) :
    Work n x (fun i => List.range (x i)) (fun i => (x i + 1) * bits (x i)) :=
  atom x .range

def zip {A B I : Type} [Model A] [Model B] {n : I → Nat} (x : I → List A) (y : I → List B) :
    Work n (fun i => (x i,y i)) (fun i => (x i).zip (y i)) (fun i => (x i).length + 1) :=
  atom (fun i => (x i,y i)) (.zip _ _)

def flatten {A I : Type} [Model A] {n : I → Nat} (x : I → List (List A)) :
    Work n x (fun i => (x i).flatten) (fun i => mass (x i) (fun l => l.length + 1)) :=
  atom x (.flatten _)

def get {A B I : Type} [Model A] [Model B] {n : I → Nat} {k : A → Nat} (x : I → (A → B)) (a : I → A) (inst : Key k) :
    Work n (fun i => (x i, a i)) (fun i => x i (a i)) (fun i => k (a i)) :=
  atom (fun i => (x i,a i)) (.get _ inst)

def group {A B I : Type} [Model A] [Model B] {n : I → Nat} [DecidableEq A] {k : A → Nat} (x : I → List (A × B)) (inst : Key k) :
    Work n x (fun i => MSSC.group (x i)) (fun i => mass (x i) (fun u => k u.1 + 1)) :=
  atom x (.group _ inst)

def scatter {A I : Type} [Model A] {n : I → Nat} [DecidableEq A] {k : A → Nat} (x : I → List (A × Int)) (inst : Key k) :
    Work n x (fun i => MSSC.scatter (x i))
      (fun i => mass (x i) (fun u => (k u.1 + (maxInput (x i) + bits (x i).length))^2)) :=
  (atom x (.scatter inst)).budget (.by_le fun _ =>
    mass_le fun _ _ => Nat.le_self_pow (by decide : 2 ≠ 0) _)

end MSSC.Work
