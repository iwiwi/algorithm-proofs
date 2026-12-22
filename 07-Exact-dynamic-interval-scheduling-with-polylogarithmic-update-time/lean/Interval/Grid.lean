module

public import Interval.Primitives

@[expose] public section

/-!
The directed version has persistent trees for both the mark and the full
transition. A grid represents an entire inclusive integer input domain.
Two cached entries at an internal node are the right endpoint and a
sample nonblank value (if present). A flat node may be split virtually.
All descents have an explicit depth bound.
-/
namespace Interval.Fast

open Page (mid)

def pick : Entry → Entry → Entry
  | none, b => b
  | some y, _ => some y

inductive Grid where
  | flat (e : Entry)
  | node (sample edge : Entry) (l r : Grid)
deriving Inhabited, Repr

namespace Grid

def sample : Grid → Entry
  | .flat e | .node e .. => e

def edge : Grid → Entry
  | .flat e | .node _ e .. => e

def left : Grid → Grid
  | .flat e => .flat e
  | .node _ _ l _ => l

def right : Grid → Grid
  | .flat e => .flat e
  | .node _ _ _ r => r

def join (l r : Grid) : Grid := .node (pick l.sample r.sample) r.edge l r

/-- A virtual split of a flat node incurs constant local work. -/
def look (t : Grid) : Nat → Nat → Nat → Nat → Entry
  | 0, _, _, _ => t.edge
  | d+1, a, b, x =>
    if x ≤ mid a b then look t.left d a (mid a b) x
    else look t.right d (mid a b+1) b x

variable {t s : Grid} {d a b p q x : Nat}

theorem look_flat (e : Entry) (d a b x : Nat) : look (.flat e) d a b x = e := by
  induction d generalizing a b with
  | zero => rfl
  | succ d ih => simp [look, left, right, ih]

/-- Splice an aligned range of the source into the destination. -/
def splice (t s : Grid) : Nat → Nat → Nat → Nat → Nat → Grid
  | 0, a, _, p, q => if p ≤ a ∧ a ≤ q then s else t
  | d+1, a, b, p, q =>
    if q < a ∨ b < p then t
    else if p ≤ a ∧ b ≤ q then s
    else join (splice t.left s.left d a (mid a b) p q)
              (splice t.right s.right d (mid a b+1) b p q)

theorem look_splice (t s : Grid) (p q : Nat) (ax : a ≤ x) (xb : x ≤ b)
    (size : b < a + 2^d) :
    (t.splice s d a b p q).look d a b x =
      if p ≤ x ∧ x ≤ q then s.look d a b x else t.look d a b x := by
  induction d generalizing a b t s with
  | zero =>
    have eq : a = x := by simp at size; omega
    subst x
    rw [splice]
    split <;> simp_all only
  | succ d ih =>
    rw [splice]
    split
    next out => rw [ite_eq_right (by omega)]
    split
    next cover => rw [ite_eq_left (by omega)]
    obtain ⟨l, r⟩ := Page.half_size size
    by_cases h : x ≤ mid a b
    · simp only [look, h, ite_true, join, left]
      exact ih t.left s.left ax h l
    · simp only [look, h, ite_false, join, right]
      exact ih t.right s.right (by omega) xb r

/-- The sample cache is valid for all nonempty nodes. At a singleton
we allow padding only with equal child values, as built by splice. -/
def shape (t : Grid) : Nat → Nat → Nat → Prop
  | 0, _, _ => t.sample = t.edge
  | d+1, a, b =>
    t.sample = pick t.left.sample t.right.sample ∧
    t.edge = t.right.edge ∧
    (a = b → ∃ e, t = .flat e) ∧
    shape t.left d a (mid a b) ∧ shape t.right d (mid a b+1) b

theorem flat_shape (e : Entry) (d a b : Nat) : shape (.flat e) d a b := by
  induction d generalizing a b with
  | zero => rfl
  | succ d ih =>
    refine ⟨?_, rfl, fun _ => ⟨_, rfl⟩, ih _ _, ih _ _⟩
    cases e <;> rfl

theorem shape_splice (p q : Nat) (ht : t.shape d a b) (hs : s.shape d a b) :
    (t.splice s d a b p q).shape d a b := by
  induction d generalizing a b s t with
  | zero => rw [splice]; split <;> assumption
  | succ d ih =>
    rw [splice]
    split
    · exact ht
    split
    · exact hs
    exact ⟨rfl, rfl, fun eq => by omega, ih ht.2.2.2.1 hs.2.2.2.1,
      ih ht.2.2.2.2 hs.2.2.2.2⟩

theorem edge_eq (wt : t.shape d a b) (ab : a ≤ b) :
    t.edge = t.look d a b b := by
  induction d generalizing t a b with
  | zero => rfl
  | succ d ih =>
    by_cases eq : a = b
    · obtain ⟨e, rfl⟩ := wt.2.2.1 eq
      rw [look_flat]; rfl
    have mb := (Page.halves (show a < b by omega)).2
    rw [look, ite_eq_right (Nat.not_le_of_gt mb)]
    exact wt.2.1.trans (ih wt.2.2.2.2 mb)

def readAt (t : Grid) (d B x : Nat) : Out :=
  (t.look d 0 B x).getD ⟨0,x⟩

def FitsGrid (t : Grid) (d B : Nat) (f : Transition) : Prop :=
  t.shape d 0 B ∧ ∀ x, x ≤ B → t.readAt d B x = f x

theorem empty_fits (d B : Nat) : FitsGrid (.flat none) d B (scan []) := by
  refine ⟨flat_shape _ _ _ _, ?_⟩
  intro x _
  simp [readAt, look_flat, scan]

end Grid
end Interval.Fast
