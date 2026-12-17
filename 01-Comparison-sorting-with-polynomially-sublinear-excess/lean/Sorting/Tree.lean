module

public import Std

@[expose] public section

/-!
# Binary query trees

A tree is fixed before an answer function is supplied.  Responses to comparisons
are its only source of information.  We distinguish the depth paid on one path
from the height of the tree, including infeasible paths.
-/

namespace Sorting

inductive Tree (Q : Type) (A : Type) where
  | leaf : A → Tree Q A
  | ask : Q → Tree Q A → Tree Q A → Tree Q A

namespace Tree

variable {Q A B R : Type}

def run (f : Q → Bool) : Tree Q A → A
  | .leaf a => a
  | .ask q l r => if f q then run f l else run f r

def depth (f : Q → Bool) : Tree Q A → Nat
  | .leaf _ => 0
  | .ask q l r => (if f q then depth f l else depth f r) + 1

def height : Tree Q A → Nat
  | .leaf _ => 0
  | .ask _ l r => max l.height r.height + 1

def outputs : Tree Q A → List A
  | .leaf a => [a]
  | .ask _ l r => l.outputs ++ r.outputs

theorem depth_le_height (f : Q → Bool) (t : Tree Q A) : depth f t ≤ t.height := by
  induction t with
  | leaf => exact Nat.le_refl _
  | ask q l r il ir =>
    simp only [depth, height]
    split <;> omega

theorem mem_outputs (f : Q → Bool) (t : Tree Q A) : run f t ∈ t.outputs := by
  induction t with
  | leaf => simp [outputs, run]
  | ask q l r il ir =>
    simp only [outputs, run, List.mem_append]
    split
    · exact Or.inl il
    · exact Or.inr ir

theorem outputs_length (t : Tree Q A) : t.outputs.length ≤ 2 ^ t.height := by
  induction t with
  | leaf => simp [outputs, height]
  | ask q l r il ir =>
    have hl : 2 ^ l.height ≤ 2 ^ max l.height r.height :=
      Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)
    have hr : 2 ^ r.height ≤ 2 ^ max l.height r.height :=
      Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)
    rw [outputs, List.length_append, height, Nat.pow_succ]
    omega

/-- Relabel the tests without seeing any answers. -/
def reindex (g : Q → R) : Tree Q A → Tree R A
  | .leaf a => .leaf a
  | .ask q l r => .ask (g q) (l.reindex g) (r.reindex g)

@[simp] theorem run_reindex (f : R → Bool) (g : Q → R) (t : Tree Q A) :
    (t.reindex g).run f = t.run (f ∘ g) := by
  induction t <;> simp_all [reindex, run]

@[simp] theorem height_reindex (g : Q → R) (t : Tree Q A) :
    (t.reindex g).height = t.height := by
  induction t <;> simp_all [reindex, height]

/-- Make the next tree depend only on the output of the preceding one. -/
def bind (t : Tree Q A) (k : A → Tree Q B) : Tree Q B :=
  match t with
  | .leaf a => k a
  | .ask q l r => .ask q (l.bind k) (r.bind k)

@[simp] theorem run_bind (f : Q → Bool) (t : Tree Q A) (k : A → Tree Q B) :
    (t.bind k).run f = (k (t.run f)).run f := by
  induction t with
  | leaf => rfl
  | ask q l r il ir =>
    simp only [bind, run, il, ir]
    split <;> rfl

@[simp] theorem depth_bind (f : Q → Bool) (t : Tree Q A) (k : A → Tree Q B) :
    (t.bind k).depth f = t.depth f + (k (t.run f)).depth f := by
  induction t with
  | leaf => simp [bind, run, depth]
  | ask q l r il ir =>
    simp only [bind, run, depth, il, ir]
    split <;> omega

/-- Discard unreachable long paths. The default value need not be correct on
an input outside the promise. -/
def cut (d : A) : Nat → Tree Q A → Tree Q A
  | _, .leaf a => .leaf a
  | 0, .ask _ _ _ => .leaf d
  | n+1, .ask q l r => .ask q (l.cut d n) (r.cut d n)

theorem height_cut (d : A) (n : Nat) (t : Tree Q A) : (t.cut d n).height ≤ n := by
  induction t generalizing n with
  | leaf => simp [cut, height]
  | ask q l r il ir =>
    cases n with
    | zero => simp [cut, height]
    | succ n =>
      simp only [cut, height]
      specialize il n
      specialize ir n
      omega

theorem run_cut (d : A) (f : Q → Bool) (n : Nat) (t : Tree Q A)
    (h : t.depth f ≤ n) : (t.cut d n).run f = t.run f := by
  induction t generalizing n with
  | leaf => simp [cut, run]
  | ask q l r il ir =>
    cases n with
    | zero => simp [depth] at h
    | succ n =>
      simp only [cut, run]
      simp only [depth, Nat.succ_le_succ_iff] at h
      split <;> simp_all

end Tree
end Sorting
