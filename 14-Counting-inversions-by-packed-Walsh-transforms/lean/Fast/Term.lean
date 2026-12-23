module

public import Inv.Assembly

@[expose] public section
namespace Fast.Tab
open Inv Inv.RAM

/-- Every intermediate value in table construction is an integer below 2^d.
Division uses y+1, including on invalid table inputs. -/
inductive Arithmetic where
  | add | sub | mul | quot | rem | lt

def Arithmetic.op (x y : Nat) : Arithmetic → Nat
  | .add => x+y
  | .sub => x-y
  | .mul => x*y
  | .quot => x/(y+1)
  | .rem => x%(y+1)
  | .lt => if x<y then 1 else 0

/-- A finite description of a scalar table entry. In the body of a sum,
none denotes its running index. -/
inductive Term : Type → Type 1 where
  | var {A} (a : A) : Term A
  | lit {A} (k : Fin 256) : Term A
  | cap {A} : Term A
  | bin {A} (o : Arithmetic) (x y : Term A) : Term A
  | pow {A} (x : Term A) : Term A
  | sum {A} (n : Term A) (f : Term (Option A)) : Term A

def extend {A B : Type} (f : A → B) (b : B) : Option A → B
  | none => b
  | some a => f a

def Term.eval (d : Nat) {A : Type} (env : A → Nat) : Term A → Nat
  | .var a => env a
  | .lit k => k.val
  | .cap => 2^d-1
  | .bin o x y => o.op (x.eval d env) (y.eval d env) % 2^d
  | .pow x => 2^((x.eval d env)%d)
  | .sum n f => total (n.eval d env) (fun i => f.eval d (extend env i)) % 2^d

def Term.depth {A : Type} : Term A → Nat
  | .var _ | .lit _ | .cap => 1
  | .bin _ x y => max x.depth y.depth + 2
  | .pow x => x.depth + 2
  | .sum n f => max n.depth f.depth + 2

def Term.rename {A B : Type} (σ : A → B) : Term A → Term B
  | .var a => .var (σ a)
  | .lit k => .lit k
  | .cap => .cap
  | .bin o x y => .bin o (x.rename σ) (y.rename σ)
  | .pow x => .pow (x.rename σ)
  | .sum n f => .sum (n.rename σ) (f.rename (Option.map σ))

variable {A B : Type} {d : Nat}

theorem Term.renamed (d : Nat) (env : B → Nat) (σ : A → B) (x : Term A) :
    (x.rename σ).eval d env = x.eval d (env ∘ σ) := by
  induction x generalizing B with
  | var | lit | cap => rfl
  | bin o x y hx hy => simp only [rename,eval,hx,hy]
  | pow x hx => simp only [rename,eval,hx]
  | @sum A n f ih hf =>
    simp only [rename,eval,ih]
    congr 1
    apply total_congr
    intro i _
    rw [hf]
    congr 1
    funext a; cases a <;> rfl

theorem enough (hd : 8 ≤ d) : 256 ≤ 2^d :=
  Nat.pow_le_pow_right (n:=2) (by decide) hd

theorem Term.bound (hd : 8 ≤ d) (x : Term A) {v : A → Nat} (hv : ∀ a, v a < 2^d) :
    x.eval d v < 2^d := by
  obtain h := enough hd
  cases x with
  | var a => exact hv a
  | lit k => exact Nat.lt_of_lt_of_le k.isLt h
  | cap => rw [eval]; omega
  | bin | sum => exact Nat.mod_lt _ (by omega)
  | pow x => exact Nat.pow_lt_pow_right (by decide) (Nat.mod_lt _ (by omega))

/-- Register 4 stores d and register 5 stores 2^d. Bank 31 cell zero is
the only memory written by the term compiler. -/
def tmp : E := .read 31 0
def D : E := .reg 4
def U : E := .reg 5
def save (x : E) : Code := .store 31 0 x

def Arithmetic.expr (x y : E) : Arithmetic → E
  | .add => x+y
  | .sub => x-y
  | .mul => x*y
  | .quot => x/(y+1)
  | .rem => x%(y+1)
  | .lt => less x y

def Term.compile (j : Nat) {A : Type} (ρ : A → Nat) : Term A → Code
  | .var a => save (.reg (ρ a))
  | .lit k => save (.lit k)
  | .cap => save (U-1)
  | .bin o x y =>
    x.compile j ρ ▷ .bind j tmp (y.compile (j+1) ρ ▷ save (o.expr (.reg j) tmp % U))
  | .pow x => x.compile j ρ ▷ save (pow2 (tmp%D))
  | .sum n f =>
    n.compile j ρ ▷ .bind j tmp (save 0 ▷ .repeat (j+1) (.reg j)
      (.bind (j+2) tmp (f.compile (j+3) (extend ρ (j+1)) ▷ save ((E.reg (j+2)+tmp)%U))))

end Fast.Tab
