module
public import Reach.NormalizeFork
public import Reach.HubRun

@[expose] public section

/-! Encoding a nested family by two tables. Branch membership is a closed interval of tail positions, and the gate is an injective label of the owner. -/
namespace Reach.LR
open Word Alg
variable {I J : Type} {Γ : Env I} {Δ : Env J} {π : J → I} {V B E : Type}
  {F : Family V B E} {a b c : B} {e f l t : E} {s : E → Bool}
  {i j x y : Nat}

abbrev Arm := Nat × Nat × Nat × Nat
abbrev Leaf := Nat × Nat × Nat
abbrev Span := Arm × Nat × Nat × Nat
abbrev Row := Span × Nat

def name (a : Arm) := a.1
def gate (a : Arm) := a.2.1
def start (a : Arm) := a.2.2.1
def stop (a : Arm) := a.2.2.2
def ident (e : Leaf) := e.1
def stamp (e : Leaf) := e.2.1
def ht (e : Leaf) := e.2.2
def lo (a : Span) := a.2.1
def hi (a : Span) := a.2.2.1
def topId (a : Span) := a.2.2.2

def holds (a : Arm) (e : Leaf) :=
  start a ≤ stamp e ∧ stamp e ≤ stop a ∧ ht e < gate a

def rival (a b : Span) := gate a.1 = gate b.1 ∧ name a.1 ≠ name b.1

def force (a : Row) (e : Leaf) := holds a.1.1 e ∧ a.2 < ht e

def tie (a : Row) (e : Leaf) :=
  holds a.1.1 e ∧ ht e = lo a.1 ∧ ht e ≤ a.2

def conflict (a b : Row) :=
  rival a.1 b.1 ∧ lo a.1 < hi b.1 ∧ lo b.1 < hi a.1

def node (e : Leaf) := pair 0 (ident e)
def focus (a : Row) := pair 0 (topId a.1)
def hub (a : Row) := pair 1 (gate a.1.1)

structure Layout (F : Family V B E) where
  bs : List Arm
  es : List Leaf
  arm : B → Arm
  leaf : E → Leaf
  listed : ∀ z, z ∈ bs ↔ ∃ a, arm a = z
  leaves : ∀ z, z ∈ es ↔ ∃ e, leaf e = z
  distinct : ∀ a b, name (arm a) = name (arm b) → a = b
  unique : ∀ e f, ident (leaf e) = ident (leaf f) → e = f
  groups : ∀ a b, gate (arm a) = gate (arm b) ↔ F.owner a = F.owner b
  height : ∀ e, ht (leaf e) = F.height e
  level : ∀ a, gate (arm a) = F.gate (F.owner a)
  inside : ∀ a e, holds (arm a) (leaf e) ↔ F.ret a e

namespace Layout
variable (D : Layout F)

theorem mem (a : B) : D.arm a ∈ D.bs := (D.listed _).mpr ⟨_,rfl⟩
theorem has (e : E) : D.leaf e ∈ D.es := (D.leaves _).mpr ⟨_,rfl⟩

theorem id_eq (e f : E) : node (D.leaf e) = node (D.leaf f) ↔ e=f :=
  ⟨fun k => D.unique e f (pair_inj k).2, by rintro rfl; rfl⟩

end Layout

end Reach.LR
