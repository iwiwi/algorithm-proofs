module

public import Diameter.Machine.Model
public import Diameter.Meter

@[expose] public section

/-!
# Realizers

A shape specifies a data representation. The auxiliary parameter k is
an upper bound on the cost multiplier of stored functions. In particular,
it does not bound the magnitude of an input integer. The multiplier can
be increased without changing any machine data.
-/

namespace Diameter.Machine

universe u v

def Done (p : Code) (s : Word) (P : Word → Prop) (t : Nat) :=
  ∃ y, Runs p s y t ∧ P y

def Calls (f x : Word) (P : Word → Prop) (t : Nat) := ∃ p e,
  f = Word.proc p e ∧ Done p (.pair x (.pair f e)) P t

variable {p q r : Code} {s f x : Word} {P Q R : Word → Prop} {a b c : Nat}

theorem Done.map (h : Done p s P a) (f : ∀ y, P y → Q y) : Done p s Q a := by
  obtain ⟨y,m,u⟩ := h
  exact ⟨_,m,f _ u⟩

theorem Done.more (h : Done p s P a) (t : a ≤ b) : Done p s P b := by
  obtain ⟨y,m,u⟩ := h
  exact ⟨_,m.more t,u⟩

theorem Calls.change (h : Calls f x P a) (j : ∀ y, P y → Q y) (t : a ≤ b) :
    Calls f x Q b := by
  obtain ⟨p,e,rfl,u⟩ := h
  exact ⟨p,e,rfl,(u.map j).more t⟩

theorem Done.bind (h : Done p s P a)
    (g : ∀ y, P y → Done q (.pair y s) Q b) :
    Done (.bind p q) s Q (a+b+1) := by
  obtain ⟨x,l,d⟩ := h
  obtain ⟨y,m,u⟩ := g _ d
  exact ⟨_,.bind l m,u⟩

theorem Done.op (o : Op) (h : Done p s P a) (g : Done q s Q b)
    (k : ∀ x y, P x → Q y → R (o.act x y)) :
    Done (.op o p q) s R (a+b+1) := by
  obtain ⟨x,l,d⟩ := h
  obtain ⟨y,m,u⟩ := g
  exact ⟨_,.op l m,k _ _ d u⟩

theorem Done.unary (o : Op) (h : Done p s P a)
    (k : ∀ x, P x → Q (o.act x (.int 0))) :
    Done (.op o p (.lit 0)) s Q (a+1+1) := by
  obtain ⟨x,l,d⟩ := h
  exact ⟨_,.op l .lit,k _ d⟩

theorem Done.apply (h : Done p s P a) (g : Done q s Q b)
    (k : ∀ x y, P x → Q y → Calls x y R c) :
    Done (.apply p q) s R (a+b+c+1) := by
  obtain ⟨x,l,d⟩ := h
  obtain ⟨y,m,u⟩ := g
  obtain ⟨t,e,rfl,w,q,j⟩ := k _ _ d u
  exact ⟨_,.apply l m q,j⟩

theorem Done.close (h : P (.proc p s)) : Done (.close p) s P 1 :=
  ⟨_,.close,h⟩

theorem Done.slot (i : Nat) (h : P (s.atPos i)) :
    Done (.slot i) s P (i+1) := ⟨_,.slot,h⟩

theorem Done.lit (i : Int) (h : P (.int i)) :
    Done (.lit i) s P 1 := ⟨_,.lit,h⟩

def allow (k w : Nat) := (k+1)*(w+1)

theorem allow.up {i j n m : Nat} (a : i ≤ j) (b : n ≤ m) :
    allow i n ≤ allow j m := Nat.mul_le_mul (Nat.succ_le_succ a) (Nat.succ_le_succ b)

structure Shape (α : Type u) where
  atGrade : Nat → α → Word → Prop
  up : ∀ {a b x y}, a ≤ b → atGrade a x y → atGrade b x y

namespace Shape

variable {α : Type u} {β : Type v}

def base (P : α → Word → Prop) : Shape α := ⟨fun _ => P,fun _ h => h⟩

def frozen (r : Shape α) (k : Nat) : Shape α := base (r.atGrade k)

def byValue (f : α → Word) : Shape α := base (fun x y => y = f x)

def via (r : Shape α) (f : β → α) : Shape β :=
  ⟨fun k x => r.atGrade k (f x),fun a h => r.up a h⟩

def both (P Q : Nat → Word → Prop) (k : Nat) (v : Word) :=
  P k v.left ∧ Q k v.right

def prod (A : Shape α) (B : Shape β) : Shape (α × β) where
  atGrade k x v := A.atGrade k x.1 v.left ∧ B.atGrade k x.2 v.right
  up h p := ⟨A.up h p.1,B.up h p.2⟩

def nat : Shape Nat := byValue Word.number
def int : Shape Int := byValue Word.int
def bool : Shape Bool := byValue Word.bit
def unit : Shape Unit := base (fun _ _ => True)
def fin (n : Nat) : Shape (Fin n) := nat.via Fin.val
def sub (A : Shape α) (p : α → Prop) : Shape (Subtype p) := A.via Subtype.val
def meter (A : Shape α) : Shape (Meter α) := A.via Meter.out
def inhabited (A : Shape α) : Shape (Inhabited α) := A.via (@Inhabited.default α)

def decision (p : Prop) : Shape (Decidable p) :=
  byValue fun d => Word.bit (@decide p d)

def arrow {B : α → Type v} (A : Shape α) (T : ∀ x, Shape (B x))
    (fee : ∀ x, B x → Nat) : Shape (∀ x, B x) where
  atGrade k f v := ∀ x y, A.atGrade 0 x y →
    Calls v y ((T x).atGrade k (f x)) (allow k (fee x (f x)))
  up h p x y q := (p x y q).change (fun _ m => (T x).up h m) (allow.up h (Nat.le_refl _))

def option (A : Shape α) : Shape (Option α) where
  atGrade k m v := match m with
    | none => v.left = .number 0
    | some a => v.left = .number 1 ∧ A.atGrade k a v.right
  up := by
    intro a b x y h w
    cases x with
    | none => exact w
    | some => exact ⟨w.1,A.up h w.2⟩

def sum (A : Shape α) (B : Shape β) : Shape (Sum α β) where
  atGrade k m v := match m with
    | .inl a => v.left = .number 0 ∧ A.atGrade k a v.right
    | .inr b => v.left = .number 1 ∧ B.atGrade k b v.right
  up := by
    intro a b x y h w
    cases x with
    | inl => exact ⟨w.1,A.up h w.2⟩
    | inr => exact ⟨w.1,B.up h w.2⟩

end Shape

end Diameter.Machine
