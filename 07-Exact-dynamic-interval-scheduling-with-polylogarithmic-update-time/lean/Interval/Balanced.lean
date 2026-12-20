module

public import Interval.Tokens

@[expose] public section

/-!
A weight-balanced search tree on endpoint occurrences. It contains
tombstones until the outer epoch ends. Rebuilding at the highest
violation pays for every occurrence whose label could have changed.
-/
namespace Interval.OrderedKeys

variable {τ : Domain}

inductive Tree (τ : Domain) where
  | empty
  | node (n : Nat) (pivot : Token τ) (l r : Tree τ)

namespace Tree

def size : (Tree τ) → Nat
  | .empty => 0
  | .node n .. => n

def elements : (Tree τ) → List (Token τ)
  | .empty => []
  | .node _ x l r => l.elements ++ x :: r.elements

def height : (Tree τ) → Nat
  | .empty => 0
  | .node _ _ l r => 1 + max l.height r.height

def fork (x : Token τ) (l r : Tree τ) := node (l.size+1+r.size) x l r

def skew (i j : Nat) : Nat := 2 * ((i-(j+1)) + (j-(i+1)))

def credit : (Tree τ) → Nat
  | .empty => 0
  | .node _ _ l r => skew l.size r.size + l.credit + r.credit

def balanced : (Tree τ) → Prop
  | .empty => True
  | .node n _ l r =>
    n = l.size+1+r.size ∧ 4*l.size ≤ 3*n ∧ 4*r.size ≤ 3*n ∧ l.balanced ∧ r.balanced

abbrev ordered (t : Tree τ) := SortedTokens t.elements

variable {t l r : Tree τ} {n d : Nat} {x : Token τ}

theorem balanced.length (h : t.balanced) : t.elements.length = t.size := by
  induction t with
  | empty => rfl
  | node n x l r il ir =>
    simp only [elements, List.length_append, List.length_cons, size]
    rw [il h.2.2.2.1, ir h.2.2.2.2, h.1]
    omega

def deep : (Tree τ) → (Tree τ)
  | .empty => .empty
  | .node _ _ l r => if l.height < r.height then r else l

theorem balanced.descend (h : t.balanced) :
    t.deep.balanced ∧ 4*t.deep.size ≤ 3*t.size ∧ t.height ≤ 1+t.deep.height := by
  cases t with
  | empty => exact ⟨True.intro, by change 0 ≤ 0; exact Nat.le_refl _, by change 0 ≤ 1; exact Nat.zero_le _⟩
  | node n x l r =>
    obtain ⟨_, ls, rs, lb, rb⟩ := h
    simp only [deep, size, height]
    split
    · exact ⟨rb, rs, by omega⟩
    · exact ⟨lb, ls, by omega⟩

theorem balanced.depth (h : t.balanced) (small : t.size < 2^d) : t.height ≤ 3*d := by
  induction d generalizing t with
  | zero =>
    cases t with
    | empty => exact Nat.le_refl _
    | node n x l r =>
      have e := h.1
      simp only [size, Nat.pow_zero] at small
      omega
  | succ d ih =>
    obtain ⟨b1, s1, h1⟩ := h.descend
    obtain ⟨b2, s2, h2⟩ := b1.descend
    obtain ⟨b3, s3, h3⟩ := b2.descend
    rw [Nat.pow_succ] at small
    have newer := ih b3 (by omega)
    omega

/-- Build a median tree. Fuel only guards termination. A nonempty
call finds the middle element by a pair of list scans. -/
def median : Nat → List (Token τ) → (Tree τ)
  | 0, _ => .empty
  | _+1, [] => .empty
  | d+1, i :: is =>
    let xs := i :: is
    let mid := xs.length / 2
    match xs.drop mid with
    | [] => .empty
    | y :: rest => fork y (median d (xs.take mid)) (median d rest)

def Exact (t : Tree τ) (xs : List (Token τ)) :=
  t.balanced ∧ t.elements = xs ∧ t.credit = 0

theorem median_exact {xs : List (Token τ)} (room : xs.length ≤ d) : Exact (median d xs) xs := by
  induction d generalizing xs with
  | zero =>
    have empty := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero room)
    subst xs
    exact ⟨by trivial, rfl, rfl⟩
  | succ d ih =>
    cases xs with
    | nil => exact ⟨by trivial, rfl, rfl⟩
    | cons i is =>
      let xs := i :: is
      let m := xs.length / 2
      have pos : 0 < xs.length := Nat.succ_pos _
      have lm : (xs.take m).length = m := by
        rw [List.length_take]; unfold m; omega
      have dr : (xs.drop m).length = xs.length - m := List.length_drop
      change xs.length ≤ d+1 at room
      rw [median]
      cases e : xs.drop m with
      | nil =>
        rw [e, List.length_nil] at dr
        unfold m at dr; omega
      | cons y rest =>
        rw [e, List.length_cons] at dr
        have sizes : rest.length ≤ m ∧ m ≤ rest.length+1 ∧
            m ≤ d ∧ rest.length ≤ d := by unfold m at *; omega
        let L := median d (xs.take m)
        let R := median d rest
        obtain ⟨hl, el, cl⟩ := ih (xs := xs.take m) (by omega)
        obtain ⟨hr, er, cr⟩ := ih (xs := rest) sizes.2.2.2
        have ll : L.size = m := hl.length.symm.trans (by rw [el, lm])
        have lr : R.size = rest.length := hr.length.symm.trans (by rw [er])
        change Exact (fork y L R) xs
        refine ⟨⟨rfl, ?_, ?_, hl, hr⟩, ?_, ?_⟩
        · omega
        · omega
        · change L.elements ++ y :: R.elements = xs
          unfold L R
          rw [el, er, ← e, List.take_append_drop]
        · change skew L.size R.size + L.credit + R.credit = 0
          rw [ll, lr, cl, cr]
          unfold skew
          omega

theorem exact_size {xs : List (Token τ)} (e : t.Exact xs) : t.size = xs.length :=
  e.1.length.symm.trans (congrArg List.length e.2.1)

end Tree
end Interval.OrderedKeys
