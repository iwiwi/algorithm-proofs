module

public import Std

@[expose] public section

/-!
The endpoint type is a parameter of the external interface. Integer
machines specialize it to natural numbers and start from zero. Jobs
can have identical endpoints, and handles can be reused after deletion.
-/
namespace Interval

structure Job (α : Type := Nat) [LT α] where
  key : Nat
  l : α
  r : α
  pos : l < r
deriving DecidableEq, Repr

abbrev Pool (α : Type := Nat) [LT α] := List (Job α)

/-- A feasible list in execution order, with release threshold t. -/
def Fits (t : Nat) : List Job → Prop
  | [] => True
  | i :: js => t ≤ i.l ∧ Fits i.r js

def Feasible (s : Pool) (t : Nat) (xs : List Job) : Prop :=
  (∀ i ∈ xs, i ∈ s) ∧ Fits t xs

def Optimal (s : Pool) (t k : Nat) : Prop :=
  (∃ xs, Feasible s t xs ∧ xs.length = k) ∧
  ∀ xs, Feasible s t xs → xs.length ≤ k

theorem Fits.weaken {xs : List Job} {a b : Nat} (h : Fits b xs) (h' : a ≤ b) :
    Fits a xs := by
  cases xs with
  | nil => trivial
  | cons i js => exact ⟨Nat.le_trans h' h.1, h.2⟩

theorem Fits.lower {xs : List Job} {a : Nat} (h : Fits a xs) :
    ∀ i ∈ xs, a ≤ i.l := by
  induction xs generalizing a with
  | nil => simp
  | cons i js ih =>
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hmem
    · exact h.1
    · exact Nat.le_trans (Nat.le_trans h.1 (Nat.le_of_lt i.pos)) (ih h.2 j hmem)

theorem Fits.ordered {xs : List Job} {a : Nat} (h : Fits a xs) :
    xs.Pairwise (fun i j => i.r ≤ j.l) := by
  induction xs generalizing a with
  | nil => exact .nil
  | cons i js ih => exact .cons h.2.lower (ih h.2)

theorem Fits.no_reuse {xs : List Job} {a : Nat} (h : Fits a xs) : xs.Nodup := by
  induction xs generalizing a with
  | nil => exact .nil
  | cons i js ih =>
    exact List.nodup_cons.mpr ⟨fun hin => Nat.not_le_of_gt i.pos (h.2.lower i hin), ih h.2⟩

inductive Edit (α : Type := Nat) [LT α] where
  | put (i : Job α)
  | del (key : Nat)
deriving DecidableEq, Repr

variable {α : Type} [LT α]

def applyEdit (s : Pool α) : Edit α → Pool α
  | .put i => i :: s
  | .del k => s.filter (fun j => j.key != k)

def Legal (n : Nat) (s : Pool α) : Edit α → Prop
  | .put i => i.key < n ∧ i.key ∉ s.map Job.key ∧ s.length < n
  | .del k => k ∈ s.map Job.key

def Valid (n : Nat) (s : Pool α) : Prop :=
  (s.map Job.key).Nodup ∧ s.length ≤ n ∧ ∀ i ∈ s, i.key < n

theorem valid_edit {n : Nat} {s : Pool α} (v : Valid n s) {e : Edit α} (h : Legal n s e) :
    Valid n (applyEdit s e) := by
  obtain ⟨nd, size, keys⟩ := v
  cases e with
  | put i =>
    obtain ⟨bound, fresh, space⟩ := h
    refine ⟨List.nodup_cons.mpr ⟨fresh, nd⟩, space, ?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | old
    · exact bound
    · exact keys j old
  | del k =>
    have sub := List.filter_sublist (p := fun j : Job α => j.key != k) (l := s)
    exact ⟨nd.sublist (sub.map _), Nat.le_trans sub.length_le size,
      fun j hj => keys j (sub.subset hj)⟩

theorem optimal_unique {s : Pool} {t m n : Nat} (h : Optimal s t m) (g : Optimal s t n) :
    m = n := by
  obtain ⟨x, hx, rfl⟩ := h.1
  obtain ⟨y, hy, rfl⟩ := g.1
  exact Nat.le_antisymm (g.2 x hx) (h.2 y hy)

end Interval
