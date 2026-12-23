module

public import Std

@[expose] public section

/-!
# A work counter

A result and the number of charged operations of its evaluation. Projections
and the Nat arithmetic on the work component are observations. They are not
instructions available to the search. Recursive calls charge their own frames.
-/

namespace Diameter

structure Meter (α : Type u) where
  out : α
  work : Nat
  deriving Repr

namespace Meter

variable {α : Type u} {β : Type v}

def unit (x : α) : Meter α := ⟨x, 1⟩

def add (a : Meter α) (d : Nat) : Meter α := ⟨a.out, d + a.work⟩

def next (a : Meter α) (f : α → Meter β) (d : Nat := 1) : Meter β :=
  let b := f a.out
  ⟨b.out, a.work + d + b.work⟩

@[simp] theorem add_out (a : Meter α) (d : Nat) : (a.add d).out = a.out := rfl
@[simp] theorem add_work (a : Meter α) (d : Nat) : (a.add d).work = d + a.work := rfl
@[simp] theorem next_out (a : Meter α) (f : α → Meter β) (d : Nat) :
    (a.next f d).out = (f a.out).out := rfl
@[simp] theorem next_work (a : Meter α) (f : α → Meter β) (d : Nat) :
    (a.next f d).work = a.work + d + (f a.out).work := rfl

/-- Indexing an already stored flat array. -/
def read [Inhabited α] (a : Array α) (i : Nat) : Meter α :=
  ⟨a[i]?.getD default, 1⟩

end Meter
end Diameter
