module

public import Fast.Compiler
public import Fast.Sample

@[expose] public section
namespace Fast.Tab
open Inv

structure Scope (X A : Type) where
  width : X → ℕ
  env : X → A → ℕ
  enough : ∀ x, 8 ≤ width x
  small : ∀ x a, env x a < 2^(width x)

variable {X Y A : Type} {Γ : Scope X A} {f g n : X → ℕ}

abbrev Scope.cap (Γ : Scope X A) (x : X) := 2^Γ.width x

theorem Scope.lower (Γ : Scope X A) (x : X) : 256 ≤ Γ.cap x := Tab.enough (Γ.enough x)

def Scope.pull (Γ : Scope X A) (a : Y → X) : Scope Y A :=
  ⟨Γ.width ∘ a,Γ.env ∘ a,fun y => Γ.enough (a y),fun y => Γ.small (a y)⟩

/-- An entry carries actual compiled syntax. The proof specification may use
arbitrary mathematical descriptions of the desired values. -/
structure Form (Γ : Scope X A) (f : X → ℕ) where
  term : Term A
  ok : ∀ x, term.eval (Γ.width x) (Γ.env x) = f x

abbrev Fiber (n : X → ℕ) := (x : X) × Fin (n x)

namespace Form

theorem lt (h : Form Γ f) (x : X) : f x < Γ.cap x :=
  h.ok x ▸ h.term.bound (Γ.enough x) (Γ.small x)

def eq (h : Form Γ f) (e : ∀ x, f x = g x) : Form Γ g :=
  ⟨h.term, fun x => (h.ok x).trans (e x)⟩

def pull (h : Form Γ f) (a : Y → X) : Form (Γ.pull a) (fun y => f (a y)) :=
  ⟨h.term,fun y => h.ok (a y)⟩

def child (h : Form Γ n) : Scope (Fiber n) (Option A) where
  width x := Γ.width x.1
  env x := extend (Γ.env x.1) x.2.val
  enough x := Γ.enough x.1
  small x a := by
    cases a with
    | none => exact x.2.isLt.trans (h.lt x.1)
    | some a => exact Γ.small x.1 a

def lift (h : Form Γ f) (k : Form Γ n) : Form k.child (fun x => f x.1) :=
  ⟨h.term.rename some,fun x => (Term.renamed _ _ _ _).trans (h.ok x.1)⟩

def idx (h : Form Γ n) : Form h.child (fun x => x.2.val) :=
  ⟨.var none,fun _ => rfl⟩

def arg (Γ : Scope X A) (a : A) : Form Γ (fun x => Γ.env x a) :=
  ⟨.var a,fun _ => rfl⟩

def num (Γ : Scope X A) (a : ℕ) (ha : a < 256 := by decide) :
    Form Γ (fun _ => a) := ⟨.lit ⟨a,ha⟩,fun _ => rfl⟩

def limit (Γ : Scope X A) : Form Γ (fun x => Γ.cap x-1) :=
  ⟨.cap,fun _ => rfl⟩

def bin (h : Form Γ f) (k : Form Γ g) (o : Arithmetic)
    (e : ∀ x, o.op (f x) (g x) < Γ.cap x) :
    Form Γ (fun x => o.op (f x) (g x)) :=
  ⟨.bin o h.term k.term,fun x => by
    rw [Term.eval,h.ok,k.ok,Nat.mod_eq_of_lt (e x)]⟩

def add (h : Form Γ f) (k : Form Γ g) (e : ∀ x, f x+g x < Γ.cap x) :
    Form Γ (fun x => f x+g x) := h.bin k .add e

def sub (h : Form Γ f) (k : Form Γ g) :
    Form Γ (fun x => f x-g x) :=
  h.bin k .sub (fun x => lt_of_le_of_lt (Nat.sub_le _ _) (h.lt x))

def mul (h : Form Γ f) (k : Form Γ g) (e : ∀ x, f x*g x < Γ.cap x) :
    Form Γ (fun x => f x*g x) := h.bin k .mul e

def div (h : Form Γ f) (k : Form Γ g) (e : ∀ x, 0 < g x) :
    Form Γ (fun x => f x/g x) :=
  (h.bin (k.sub (num Γ 1)) .quot (fun x =>
    lt_of_le_of_lt (Nat.div_le_self _ _) (h.lt x))).eq (fun x => by
      rw [Arithmetic.op,Nat.sub_add_cancel (e x)])

def rem (h : Form Γ f) (k : Form Γ g) (e : ∀ x, 0 < g x) :
    Form Γ (fun x => f x%g x) :=
  (h.bin (k.sub (num Γ 1)) .rem (fun x =>
    lt_of_le_of_lt (Nat.mod_le _ _) (h.lt x))).eq (fun x => by
      rw [Arithmetic.op,Nat.sub_add_cancel (e x)])

def pow (h : Form Γ f) (e : ∀ x, f x < Γ.width x) :
    Form Γ (fun x => 2^(f x)) :=
  ⟨.pow h.term,fun x => by rw [Term.eval,h.ok,Nat.mod_eq_of_lt (e x)]⟩

theorem total_fin (n : ℕ) (f : ℕ → ℕ) :
    total n f = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp
  | succ n ih => rw [total_succ,Fin.sum_univ_castSucc,ih]; rfl

def sum (h : Form Γ n) {a : Fiber n → ℕ} (k : Form h.child a)
    (e : ∀ x, (∑ i : Fin (n x), a ⟨x,i⟩) < Γ.cap x) :
    Form Γ (fun x => ∑ i : Fin (n x), a ⟨x,i⟩) := by
  refine ⟨.sum h.term k.term,fun x => ?_⟩
  rw [Term.eval,h.ok,total_fin]
  have he (i : Fin (n x)) :
      k.term.eval (Γ.width x) (extend (Γ.env x) i.val) = a ⟨x,i⟩ := k.ok ⟨x,i⟩
  rw [Fintype.sum_congr _ _ he,Nat.mod_eq_of_lt (e x)]

end Form
end Fast.Tab
