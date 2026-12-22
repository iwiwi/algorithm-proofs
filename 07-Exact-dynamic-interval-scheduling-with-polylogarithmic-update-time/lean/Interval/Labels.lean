module

public import Interval.Balanced

@[expose] public section

/-!
Dyadic labels of search-tree positions. Equal tokens may occur more than
once, since a handle may be used again within one epoch. The first equal
position along a search path is used consistently.
-/
namespace Interval.OrderedKeys.Tree

variable {τ : Domain}

variable {n d a : Nat} {x y z : Token τ} {l r t : Tree τ}

theorem ordered_node :
    (node n z l r).ordered ↔ l.ordered ∧ r.ordered ∧
      (∀ i ∈ l.elements, i ≤ z) ∧ (∀ i ∈ r.elements, z ≤ i) := by
  simp only [ordered, SortedTokens, elements, List.pairwise_append, List.pairwise_cons]
  constructor
  · rintro ⟨ol, ⟨ge, or⟩, all⟩
    exact ⟨ol, or, fun i m => all _ m _ (List.mem_cons_self ..), ge⟩
  · rintro ⟨ol, or, le, ge⟩
    refine ⟨ol, ⟨ge, or⟩, ?_⟩
    intro i m j q
    rcases List.mem_cons.mp q with rfl | q
    · exact le i m
    · exact Token.trans (le i m) (ge j q)

theorem ordered.lower (o : (node n z l r).ordered)
    (m : x ∈ (node n z l r).elements) (lt : x < z) : x ∈ l.elements := by
  rcases List.mem_append.mp m with m | m
  · exact m
  rcases List.mem_cons.mp m with rfl | m
  · exact False.elim (Token.irrefl _ lt)
  exact False.elim (((ordered_node.mp o).2.2.2 x m) lt)

theorem ordered.upper (o : (node n z l r).ordered)
    (m : x ∈ (node n z l r).elements) (lt : z < x) : x ∈ r.elements := by
  rcases List.mem_append.mp m with m | m
  · exact False.elim (((ordered_node.mp o).2.2.1 x m) lt)
  rcases List.mem_cons.mp m with rfl | m
  · exact False.elim (Token.irrefl _ lt)
  exact m

def code : (Tree τ) → Nat → Nat → (Token τ) → Nat
  | .empty, _, a, _ => a
  | .node .., 0, a, _ => a
  | .node _ z l r, d+1, a, x =>
    if x < z then code l d a x
    else if z < x then code r d (a+2^d) x
    else a+2^d

theorem ordered.bounds (o : t.ordered) (short : t.height ≤ d)
    (m : x ∈ t.elements) (a : Nat) :
    a < t.code d a x ∧ t.code d a x < a + 2^d := by
  induction t generalizing d a with
  | empty => contradiction
  | node n z l r il ir =>
    rw [height] at short
    cases d with
    | zero => omega
    | succ d =>
      have pos : 0 < 2^d := Nat.pow_pos (by decide)
      rw [code, Nat.pow_succ]
      split
      next lt =>
        have := il (d := d) (ordered_node.mp o).1 (by omega) (o.lower m lt) a
        omega
      split
      next gt =>
        have := ir (d := d) (ordered_node.mp o).2.1 (by omega) (o.upper m gt) (a+2^d)
        omega
      · omega

theorem ordered.rank (o : t.ordered) (short : t.height ≤ d) (m : x ∈ t.elements)
    (v : y ∈ t.elements) (xy : x < y) (a : Nat) : t.code d a x < t.code d a y := by
  induction t generalizing d a with
  | empty => contradiction
  | node n z l r il ir =>
    rw [height] at short
    cases d with
    | zero => omega
    | succ d =>
      have hl : l.height ≤ d := by omega
      have hr : r.height ≤ d := by omega
      have left := (ordered_node.mp o).1
      have right := (ordered_node.mp o).2.1
      rw [code, code]
      by_cases lo : y < z
      · have xz := Token.left xy (Token.weak lo)
        rw [ite_eq_left lo, ite_eq_left xz]
        exact il left hl (o.lower m xz) (o.lower v lo) a
      by_cases hi : z < x
      · have zy := Token.right (Token.weak hi) xy
        rw [ite_eq_right (show ¬x < z from Token.weak hi), ite_eq_left hi, ite_eq_right lo, ite_eq_left zy]
        exact ir right hr (o.upper m hi) (o.upper v zy) (a+2^d)
      rw [ite_eq_right lo, ite_eq_right hi]
      split
      next xz =>
        have small := left.bounds hl (o.lower m xz) a
        split
        next zy =>
          have large := right.bounds hr (o.upper v zy) (a+2^d)
          omega
        · exact small.2
      next xz =>
        have zy := Token.right (show z ≤ x from xz) xy
        rw [ite_eq_left zy]
        exact (right.bounds hr (o.upper v zy) (a+2^d)).1

end Interval.OrderedKeys.Tree
