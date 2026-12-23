module

public import Diameter.Machine.Realization

@[expose] public section

/-!
# Representations of sequences
-/

namespace Diameter.Machine

universe u v

inductive Rows {α : Type u} (R : α → Word → Prop) : List α → List Word → Prop
  | nil : Rows R [] []
  | cons : R x y → Rows R xs ys → Rows R (x::xs) (y::ys)

namespace Rows

variable {α : Type u} {β : Type v} {R : α → Word → Prop} {S : β → Word → Prop}
  {x : α} {y : Word} {xs zs : List α} {ys vs : List Word}

theorem length (p : Rows R xs ys) : ys.length = xs.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem map (f : α → β) (p : Rows R xs ys) (h : ∀ x y, R x y → S (f x) y) :
    Rows S (xs.map f) ys := by
  induction p with
  | nil => exact .nil
  | cons a _ ih => exact .cons (h _ _ a) ih

theorem weaken {T : α → Word → Prop} (p : Rows R xs ys) (h : ∀ x y, R x y → T x y) :
    Rows T xs ys := by simpa only [List.map_id] using p.map id h

theorem append (p : Rows R xs ys) (q : Rows R zs vs) : Rows R (xs++zs) (ys++vs) := by
  induction p with
  | nil => exact q
  | cons a _ ih => exact .cons a ih

theorem reverse (p : Rows R xs ys) : Rows R xs.reverse ys.reverse := by
  induction p with
  | nil => exact .nil
  | cons a _ ih =>
    rw [List.reverse_cons,List.reverse_cons]
    exact ih.append (.cons a .nil)

theorem take (p : Rows R xs ys) (i : Nat) : Rows R (xs.take i) (ys.take i) := by
  induction p generalizing i with
  | nil => simp [Rows.nil]
  | cons a _ ih =>
    cases i with
    | zero => exact .nil
    | succ i => exact .cons a (ih i)

theorem drop (p : Rows R xs ys) (i : Nat) : Rows R (xs.drop i) (ys.drop i) := by
  induction p generalizing i with
  | nil => simp [Rows.nil]
  | cons a h ih =>
    cases i with
    | zero => exact .cons a h
    | succ i => exact ih i

theorem get (p : Rows R xs ys) (i : Nat) (t : i < xs.length) :
    R xs[i] (ys[i]?.getD (.int 0)) := by
  induction p generalizing i with
  | nil => simp at t
  | cons a _ ih =>
    cases i with
    | zero => exact a
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ t)

theorem head (p : Rows R (x::xs) ys) : R x (ys[0]?.getD (.int 0)) := p.get 0 (by simp)

theorem tail (p : Rows R (x::xs) ys) : Rows R xs (ys.drop 1) := p.drop 1

theorem small (p : Rows R xs ys) {i : Nat} (q : i < xs.length) : i < ys.length :=
  p.length.symm ▸ q

theorem atAll (xs : List α) (f : α → Word) (h : ∀ x, R x (f x)) : Rows R xs (xs.map f) := by
  induction xs with
  | nil => exact .nil
  | cons x _ ih => exact .cons (h x) ih

end Rows

namespace Shape

variable {α : Type u}

def list (A : Shape α) : Shape (List α) where
  atGrade k xs y := Rows (A.atGrade k) xs y.list
  up h m := m.weaken (fun _ _ => A.up h)

def array (A : Shape α) : Shape (Array α) := A.list.via Array.toList

end Shape

end Diameter.Machine
